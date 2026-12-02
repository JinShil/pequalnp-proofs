# A lower bound of 14 for L-meta-125030

Lean checks that every circuit representing the posted table has at least 14 gates when it has fan-in two, reads backward from 12 input wires, and uses at most one NOT. The theorem is `PEqualNP.Lease125030FastLower.checkedFourteen` in [CheckedFourteenBound.lean](src/CheckedFourteenBound.lean).

The [15-gate circuit](../L_meta_125030_upper_bound.lean) and this lower bound leave two possible minimum sizes, 14 and 15. The exclusion of 14 gates is still under verification.

Run the certificate with the repository's pinned toolchain and built dependencies. From the repository root, run

```sh
cd lean
lake env python ../notes/data/L-meta-125030/lower14/verify.py
```

The script compiles the certificate and prints the final theorem's axiom dependencies.
