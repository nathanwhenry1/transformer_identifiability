# Palomar submission draft

Before submission, edit `project.responsible_maintainers` in
[formalization.yaml](formalization.yaml).

The Comparator configuration matches CONTRIBUTING §2.3. This source/configuration
review does not constitute a Comparator or NanoDa verification run. Commit the
submission files and select the resulting full commit SHA before submitting.

The technical files have no personal-information blanks:

- `Challenge.lean` states the two results and defines the model using only Mathlib.
- `Solution.lean` imports the existing proved declarations, independently of Challenge.
- `comparator.json` selects the two theorem names and enables NanoDa replay.
  Palomar enforces NanoDa independently of the submitted switch.
  `definition_names` is empty because there are no definition holes; Comparator
  compares the definitions reached by the theorem statements automatically.
- `lakefile.toml` registers both modules as separate build targets.

The two `sorry` proofs in Challenge are intentional: do not fill them. They are
excluded from the proof-development audit and the metadata's proof-hole counts.
Never import Challenge into Solution or into the proof library.

Before submission, run:

```sh
lake exe cache get
make check
lake env lean Solution.lean
```