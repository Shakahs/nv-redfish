// SPDX-License-Identifier: Apache-2.0
use clap::Parser;
use nv_redfish_csdl_compiler::compiler::SchemaBundle;
use nv_redfish_csdl_compiler::edmx::Edmx;
use nv_redfish_csdl_compiler::generator::client_rust::odata::generate_libraries;
use std::{fs, path::PathBuf};

#[derive(Parser)]
struct Arguments {
    metadata: PathBuf,
    libraries: PathBuf,
    output: PathBuf,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = Arguments::parse();
    let metadata = Edmx::parse(&fs::read_to_string(args.metadata)?)?;
    let bundle = SchemaBundle::new(vec![metadata], vec![]);
    let service = bundle.compile_odata().map_err(|error| error.to_string())?;
    let libraries = serde_json::from_slice(&fs::read(args.libraries)?)?;
    fs::create_dir_all(&args.output)?;
    for (name, tokens) in generate_libraries(&service, &libraries)? {
        let source = syn::parse2(tokens).map_err(|error| format!("{name}: {error}"))?;
        fs::write(args.output.join(format!("{name}.rs")), prettyplease::unparse(&source))?;
    }
    Ok(())
}
