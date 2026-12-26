# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact replay of every computed number and table in `c04-loops-of-every-even-length`. | Sections 2, 3, 4, 7 | 1 s |
| `paper/figures/make_census.py` | Generate Figure 3: Even-Length Cycle Census (L = 2..36) & Minimum-Element Growth. | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner Hero Graphic for c04-loops-of-every-even-length. | not named in the text | 1 s |
| `paper/figures/make_steps12.py` | Generate Figure 2: 12-Step Binary Halving Cascade & 322-Term Independent-Set Decomposition. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-21-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `961cfb416a2861c2867e1921f80dbcb1c6e724ff27c755ac5f2de400f8f8a762`; of this copy: `de5de5393bdc80eab20a188aacb32e093644c0aacbfa64fb5352a56a79c460b2`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
