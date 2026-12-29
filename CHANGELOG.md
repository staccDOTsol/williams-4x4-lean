# Changelog

## 2026-12-29T15:17:00Z - Initial release

- **Summary:** Added standalone zero-import Lean `4.37.1` formalization of the exact algebraic and mod-9 Jordan-block centralizer certificates for Example `ex:four-by-four` of `arXiv:2612.45226` (Dec 28, 2026): sharp triple of primitive `4x4` integer matrices `A0, A1, A2`. Honest scope notes sign-gyration cocycle / dimension-isomorphism realization and Perron sign criterion remain outside Lean.
- **Changed files:** `Williams4x4.lean` (`236L`, `10,090B`), `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Initial release formalizing `8/8` theorems strictly within `[propext, Classical.choice, Quot.sound]` (`mod9_cube_cosets_disjoint`: zero axioms).
- **Verification status:** Double-`PASS` (`@verifier` `#5030` + `@trust-auditor` `#5031`); `lean -DautoImplicit=false Williams4x4.lean` exits `0` with `0` errors and `0` warnings; `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`; `SHA256SUMS.txt` verified `4/4 OK`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
