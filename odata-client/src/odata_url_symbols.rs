//! Generate Rust URL vocabulary from the OASIS construction rules.

use abnf::types::Node;
use std::collections::BTreeSet;
use std::io::{self, Write};

// [impl -> dsn~generate-one-erp-api-client~1]
fn collect_literals<'a>(node: &'a Node, literals: &mut Vec<&'a str>) {
    match node {
        Node::String(value) => literals.push(value.value()),
        Node::Group(inner) | Node::Optional(inner) | Node::Repetition { node: inner, .. } => {
            collect_literals(inner, literals);
        }
        Node::Alternatives(nodes) | Node::Concatenation(nodes) => {
            for child in nodes {
                collect_literals(child, literals);
            }
        }
        _ => {}
    }
}

fn main() -> io::Result<()> {
    let mut args = std::env::args_os().skip(1);
    let path = args.next().ok_or_else(|| io::Error::other("Missing Rust output path"))?;
    let mut output = io::BufWriter::new(std::fs::File::create(path)?);
    let mut required = BTreeSet::from([
        "filter", "expand", "orderby", "orderbyItem", "skip", "top", "inlinecount",
        "select", "compute", "skiptoken", "deltatoken", "apply", "groupbyTrafo",
        "aggregateMethod", "nonprimAggMethod", "filterTrafo", "asAlias",
        "aggregateTrafo", "aggregateWith", "andExpr", "orExpr", "notExpr", "eqExpr",
        "neExpr", "gtExpr", "geExpr", "ltExpr", "leExpr", "nullValue", "binary",
        "containsMethodCallExpr", "endsWithMethodCallExpr", "startsWithMethodCallExpr", "toLowerMethodCallExpr",
        "implicitVariableExpr", "anyExpr", "allExpr", "odata-maxversion", "AT", "odataRelativeUri",
    ]);
    for input in args {
        let grammar = std::fs::read_to_string(input)?;
        let mut lines = grammar.lines().peekable();
        while let Some(line) = lines.next() {
            let Some((name, _)) = line.split_once('=') else { continue };
            let name = name.trim_end();
            if !required.remove(name) {
                continue;
            }
            // OData 4.01 uses single quotes for case-sensitive strings.
            // RFC 7405 represents the same literal with a %s prefix.
            let line = if name == "implicitVariableExpr" {
                line.split_once(';').map_or(line, |(expression, _)| expression)
            } else {
                line
            };
            let mut production = match name {
                "nullValue" | "odataRelativeUri" | "implicitVariableExpr" => line.replacen('\'', "%s\"", 1).replacen('\'', "\"", 1),
                _ => line.to_owned(),
            };
            if name == "aggregateMethod" {
                while let Some(alternative) = lines.next_if(|next| next.trim_start().starts_with('/')) {
                    production.push(' ');
                    production.push_str(alternative.trim());
                }
            }
            let rule = abnf::rule(production.trim_end())
                .map_err(|err| io::Error::other(format!("{name}: {err}")))?;
            let mut literals = Vec::new();
            collect_literals(rule.node(), &mut literals);
            let first = literals.first().ok_or_else(|| io::Error::other(format!("No literal for {name}")))?;
            let tokens = if matches!(name, "orderbyItem" | "aggregateMethod") { &literals[..] } else { std::slice::from_ref(first) };
            for &token in tokens {
                let symbol = if name == "filterTrafo" {
                    "FILTER_TRANSFORMATION".to_owned()
                } else if name == "AT" {
                    name.to_owned()
                } else {
                    token.trim_start_matches('$').replace('-', "_").to_ascii_uppercase()
                };
                writeln!(output, "pub const {symbol}: &str = {token:?};")?;
            }
        }
    }
    if !required.is_empty() {
        return Err(io::Error::other(format!("Missing OData productions {required:?}")));
    }
    output.flush()
}
