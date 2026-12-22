import Lean

/-!
# Build rule: only the three standard axioms

Every top-level theorem about this model must depend on nothing beyond the three
axioms that all of Lean's mathematics rests on: `propext`, `Classical.choice`
and `Quot.sound`.

`#only_standard_axioms name` checks this for one theorem. If the theorem, or
anything it uses, depends on any other axiom, the build fails. Each file of
top-level statements ends with one such line per theorem.

This rules out, among others: unfinished proofs (`sorry`), proofs that trust
Lean's compiler (`native_decide`, `bv_decide`), and specifications that
declare facts without proving them.
-/

open Lean Elab Command

namespace RiscvVirt

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#only_standard_axioms " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← collectAxioms name
  let extra := axioms.toList.filter fun a => !standardAxioms.contains a
  unless extra.isEmpty do
    throwError "{name} depends on axioms outside the standard three: {extra}"

/-- The rule applied to a trivial theorem, so that the check itself is exercised by every build. -/
theorem selfTest (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩

#only_standard_axioms selfTest

end RiscvVirt
