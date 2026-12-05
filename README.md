# Marked Regular Expressions in Coq/Rocq

## Description

The project formalizes a variant of regular expressions in Coq (Rocq), following the paper\
*[A Play on Regular Expressions](http://sebfisch.github.io/haskell-regexp/regexp-play.pdf)* [by Fischer, Huch, and Wilke (ICFP 2010)](http://sebfisch.github.io/haskell-regexp/regexp-play.pdf).

It includes:

* A Coq model of regular expressions (`Reg`), marked (`MReg`), and cached (`CMReg`) versions.
* Verified properties such as correctness of the matcher.
* Extraction of verified OCaml code for matching strings.

## Files

### [Reg.v](theories/Reg.v)

This first file presents the syntax and the semantics we will be using in this project.
It defines what is a *Regular Expression* (or *regexp* for short), and what it means for a word to be *accepted* by a regexp.

### [RegAccept.v](theories/RegAccept.v)
### [Util.v](theories/Util.v)

## Reproducibility

### Environment

* **OCaml version:** 4.14.2
* **Rocq version:** 9.3.0
* **Opam version:** 2.3.0

```bash
$ rocq --version
The Rocq Prover, version 9.3
compiled with OCaml 4.14.2
$ opam --version
2.3.0
```

### Verification

After running `make`, the build should finish without errors.

Expected output (ending lines):

```bash
$ make
rocq makefile -f _CoqProject -o Makefile.rocq
ROCQ DEP VFILES
ROCQ compile theories/Util.v
ROCQ compile theories/Reg.v
ROCQ compile theories/RegAccept.v
```

## License

This project is licensed under the [MIT License](LICENSE).

© 2026 Alex Martinez Rivera
