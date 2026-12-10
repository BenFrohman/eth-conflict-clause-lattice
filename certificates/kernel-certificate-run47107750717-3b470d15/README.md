# Official CI kernel certificate: run 47107750717 on commit 3b470d15

`kernel-certificate-run47107750717.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 15720822320) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/eth-conflict-clause-lattice/actions/runs/47107750717 (conclusion: success)
- Commit: 3b470d1515bf904074be47532867c9d4c1599fb9 (main, "Merge pull request #7 from BenFrohman/ga50-ci-layout")
- Run date: 2026-12-03 06:39 CT (12:39 UTC)
- Artifact expires on GitHub: 2027-03-03
- Zip SHA-256: 70d0daef48af903e31c231e11804d4cc32ee5b1a0289f78a8d0b6e8abb6b5deb

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at 3b470d15 are identical to those on `main` when this file was added.

Contents (8 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, leanchecker.txt, modules.txt, sorry-scan.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (1984 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 69 theorems in 4 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 5 of 5 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 41794839338, run 43937903749) are unchanged and kept as history.
