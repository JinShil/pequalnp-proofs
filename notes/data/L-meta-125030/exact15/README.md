# Exact 15-gate bound for L-meta-125030

Lean checks that the posted table needs exactly 15 gates among circuits with
fan-in two, backward reads from 12 input wires, and at most one NOT.

[CompleteExactModules.lean](src/CompleteExactModules.lean) contains the 15-gate
witness and combines the three cases that rule out circuits of size at most 14.
Its theorem is `PEqualNP.Outside.V_meta_125030__k15`. The axiom audit reports
`propext`, `Classical.choice`, and `Quot.sound`.

Rebuild the modular certificate with the repository's pinned toolchain and
built Lean dependencies.

```sh
cd lean
lake env python ../notes/data/L-meta-125030/exact15/verify.py
```

The script checks each module in dependency order and audits the final theorem.
