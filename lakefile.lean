import Lake
open Lake DSL
package grindtest where
  leanOptions := #[⟨`autoImplicit, false⟩]
@[default_target]
lean_lib GrindTest
