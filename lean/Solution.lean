module

public import Erdos776

@[expose] public section

/-!
# Proved Solution for Erdős Problem #776

Re-exports `Erdos776.IsRGood`, `Erdos776.n0`, and `Erdos776.erdos_776` proved in `Erdos776`
with zero `sorry`, pure kernel `decide` (no `native_decide`), and only the standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/
