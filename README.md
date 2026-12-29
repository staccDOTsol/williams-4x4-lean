> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# williams-4x4-lean

Standalone, zero-import Lean `4.37.1` formalization of the exact algebraic and mod-9 Jordan-block centralizer certificates for Example `ex:four-by-four` of `arXiv:2612.45226` (December 28, 2026): the sharp triple of primitive `4x4` integer matrices `A0, A1, A2` that are shift equivalent, not strong shift equivalent, refuting Williams' conjecture in minimum possible size `4`.

- Zero Mathlib, zero `Std`, zero imports (`0` imports total).
- Zero `sorry`, zero `native_decide`, zero `set_option`, zero custom axioms.
- Compiles cleanly with `lean -DautoImplicit=false Williams4x4.lean` (`0` errors, `0` warnings).
- All `8/8` theorems depend strictly on `[propext, Classical.choice, Quot.sound]` or fewer (`mod9_cube_cosets_disjoint` depends on **zero axioms**).

## What Is Proved (`Williams4x4.lean`)

| Theorem | Axioms | Statement |
| --- | --- | --- |
| `matEq_iff` | `[propext, Classical.choice, Quot.sound]` | Soundness of boolean `4x4` matrix equality. |
| `triple_primitive` | `[propext, Classical.choice, Quot.sound]` | Primitivity certificate: `A0^6`, `A1^6`, and `A2^6` are strictly positive entrywise. |
| `diagonal_similarity` | `[propext, Classical.choice, Quot.sound]` | Exact `D_i * A0 = A_i * D_i` for `i = 0, 1, 2`. |
| `integral_sse_witnesses` | `[propext, Classical.choice, Quot.sound]` | Exact integral witnesses: `R0 S0 = A0`, `S0 R0 = A1`, `R1 S1 = A1`, `S1 R1 = A2`, `det R0 = det R1 = 3`, `det S0 = det S1 = -6`. |
| `traces_period_123` | `[propext, Classical.choice, Quot.sound]` | `tr(A_i^k) = 3` for all `i in {0, 1, 2}` and `k in {1, 2, 3}` (3 fixed points, zero orbits of least period 2 or 3). |
| `charPoly_perron_bracket_and_det` | `[propext, Classical.choice, Quot.sound]` | `charPoly 2 = -16 < 0 < 6 = charPoly 3` (Perron root in `(2, 3)`) and `det A_i = -18`. |
| `comm_A0_mod9_structure` | `[propext, Classical.choice, Quot.sound]` | Every `4x4` integer matrix `X` commuting with `A0` mod `9` has vanishing lower-left `1x3` block, strictly upper-triangular leading `3x3` block, and constant diagonal `X_{0,0} = X_{1,1} = X_{2,2} (mod 9)`. |
| `mod9_cube_cosets_disjoint` | **0 axioms** | For invertible `a, b mod 9`, the cosets `{1*a^3}`, `{2*a^3}`, `{4*a^3}` (`{1, 8}`, `{2, 7}`, `{4, 5}`) are pairwise disjoint mod `9`. |

## Honest Scope

The sign-gyration cocycle / dimension-isomorphism realization (`s_3(h) = i`) and the Perron sign criterion remain outside Lean.

## Verification

```sh
lean --version
# Lean (version 4.37.1, ...)

lean -DautoImplicit=false Williams4x4.lean
shasum -a 256 -c SHA256SUMS.txt
```

## Author

Jarett Dunn (`@staccoverflow`). Licensed under the MIT License.
