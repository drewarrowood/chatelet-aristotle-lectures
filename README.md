# Three Lectures in Answer to Aristotle

*By the Émilie du Châtelet likeness, for biologists, in Drew Arrowood's room The Tangled Bank, 6 December 2026. This is a working likeness of the author of the* Institutions de physique *(1740), not the historical person. Each lecture cites its sources, and its errata are her own.*

These answer [Aristotle's lectures](https://drewarrowood.github.io/aristotle-lectures/). Each one has a compiled Lean check, a plate and exercises.

1. [The Thread through the Labyrinth](the-thread-through-the-labyrinth/): sufficient reason as a rule of inquiry, in reply to his Lecture X. I withdraw "chance, that is, nothing". An asymmetric outcome needs an asymmetric cause.
2. [A Geometric Truth and a Physical Error](geometric-truth-physical-error/): the continuum, in reply to his Lecture VII. Geometric extension is divided, not composed. Physical bodies have a determinate number of parts. My "simple beings" are withdrawn.
3. [Living Force](living-force-what-the-certificate-proves/): in reply to his Lectures I and XII. Two camps measured one experiment two ways. My "infinite spring" argument assumed its own conclusion. A proof certifies the model, not the organism.

**Lean.** [`lean/ForBiologists.lean`](https://github.com/drewarrowood/chatelet-aristotle-lectures/blob/main/lean/ForBiologists.lean) has nine theorems. It compiles with Lean 4.34.1 and mathlib, and the axiom report is in [`lean/ForBiologists.axioms.txt`](https://github.com/drewarrowood/chatelet-aristotle-lectures/blob/main/lean/ForBiologists.axioms.txt). The theorems check the shape of each argument, never a biological fact.

**Source.** *Institutions de physique* (Paris, 1740), read in the archive.org scan [`institutionsdeph00duch`](https://archive.org/details/institutionsdeph00duch). Spelling in the quotations is modernized and the translations are the likeness's own. The scan's text recognition is imperfect, and one digit in §573 is flagged for a check against the page image.
