# Publishing a project

Every project in this repository follows this layout and this procedure. Each published version is a git tag.

## 1. Layout

```
projects/<name>/
  README.md        title, author, result, files, build commands, versions
  main.pdf         the paper
  main.tex         single-file source of main.pdf, bibliography included
  REVIEW.md        main theorem and the definitions it depends on
  Paper.lean       correspondence between the paper and the Lean development
  lean/
    lakefile.toml
    lean-toolchain
    lake-manifest.json
    <Name>.lean    root import
    <Name>/        Lean sources
```

A project may also keep a `LICENSE` file. Nothing else belongs in the project directory: no build logs, verification records, hash manifests, archives, notes, or scripts. The Lean sources are exactly the transitive import closure of `<Name>.lean`.

The CI workflow `.github/workflows/<name>.yml` builds `lean/`, compiles `Paper.lean`, and rejects `sorry`, `admit`, `native_decide`, and `axiom` declarations.

## 2. The files

### README.md

```markdown
# <paper title>

<author> — <email>

<one paragraph: the main results, as in the abstract>

| File | Contents |
| --- | --- |
| [main.pdf](main.pdf) | The paper |
| [main.tex](main.tex) | Its source (LuaLaTeX) |
| [REVIEW.md](REVIEW.md) | The formal main theorems and the definitions they use |
| [Paper.lean](Paper.lean) | Numbered results of the paper and their Lean declarations |
| [lean/](lean) | The Lean development |

## Building

~~~sh
cd lean
lake exe cache get
lake build
lake env lean ../Paper.lean
~~~

## Versions

- `<tag>` (<date the tag is created>): <one line>.
- `<earlier tag>` (<date>): <one line>.

## License

The paper is distributed under CC BY 4.0.
```

### REVIEW.md

For a reader who checks that the formal statements say what the paper says. Keep it to these four sections and no others.

1. **Main theorems.** For each headline result of the paper (its main theorems and corollaries), the one declaration that states it; supporting forms go in Paper.lean only. For each: the statement as printed in the paper, then the Lean statement verbatim in a code block, with its file.
2. **Definitions.** Every project definition the main theorems use, in dependency order, until only Lean and Mathlib vocabulary remains. Each: the code verbatim, its file, and one or two sentences of mathematical meaning. Explain a Lean convention only where it affects the meaning (for example `x⁻¹ = 0` at `x = 0`).
3. **Differences.** For each main theorem whose Paper.lean entry is `[variant]` or `[text]`, the same one-line note as in Paper.lean. For the other numbered results, refer to Paper.lean.
4. **Checking.** The build commands and the expected axiom output.

### Paper.lean

```lean
/-
<paper title>, version <tag>.
Each numbered result of main.tex, in order, is marked
  [exact]   the Lean declarations imply it as printed, up to notation and specialization;
  [variant] the Lean declarations state it with the difference given;
  [text]    it is proved in the paper only, for the reason given.
<at most two lines of notation, e.g. how bodies are labelled>
-/
import <Name>

/-! ## Axioms of the main theorems -/

/-- info: '<decl>' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms <decl>

/-! ## Theorem 1.1 [exact] -/
#check @<decl>

/-! ## Lemma 2.3 [variant] energy -1 only -/
#check @<decl>

/-! ## Lemma 2.4 [text] standard continuous dependence for ODEs -/
```

Only public declarations. One entry per numbered result, in the order of the paper; an entry may `#check` several declarations, and a `[text]` entry may `#check` the declarations that replace its argument. `[exact]` covers a Lean statement that is stronger than the printed one when the printed one follows by instantiating it (for example, a solution of energy `-1` is a solution of negative energy). A Lean statement that is a special case, needs an extra hypothesis, or has a weaker conclusion is `[variant]`, and its note says which; this includes a hypothesis that the paper derives from another numbered result, unless a Lean declaration also makes that derivation. For a definition, `[exact]` means the Lean definition is the printed one up to notation. Copy each `#guard_msgs` docstring from the actual output. The axiom block lists the main theorems of REVIEW.md Section 1.

### main.tex

One file that compiles to `main.pdf` with no other inputs. The formalization section cites the project by its tag, `https://github.com/andersonwu2000/Asterism-formalizations/tree/<tag>/projects/<name>`, gives file paths relative to the project directory (`lean/<Name>/...`), names the Lean declaration of each main result with its scope, and says in one sentence that Paper.lean lists the numbered results and REVIEW.md the definitions. A sentence in the abstract or introduction about what is formalized has exactly the scope of the formalization section.

## 3. Writing

These rules apply to main.tex, README.md, REVIEW.md, Paper.lean, and the comments in the Lean sources.

- State facts. No review or verification status, no record of past runs, no history of the work, no names of private notes or files. Lean comments refer to the current paper by its numbers (Lemma 3.8, (9)); no references to earlier drafts, no `file:line` references, no notes on where code was copied from.
- No defensive text: no repeated disclaimers, no comments on the document itself. A sentence that fixes what a theorem is about (for example, how syzygies are recorded, or which reading of a problem is answered) is scope, not defence, and stays; say it once.
- The author-contributions statement of the paper says how AI tools were used and nothing more.
- The words `sorry`, `admit`, `native_decide` and a line-initial `axiom` do not appear in .lean files, comments included.
- Keep the line endings each file already has.
- No step of a proof depends on a computer calculation that the paper does not show. Rational inequalities that a reader can check by hand may be checked by `norm_num`; coefficient tables, multi-digit certificates, `native_decide`, and external programs are not used.
- The five-body project keeps the polynomial identity certificates printed in its appendices; they predate this rule.

## 4. Procedure

1. Start only when the paper and the Lean development are final, and the natural-language proof has passed an independent full-chain check.
2. Tag the current published version of the project, if any, before replacing it.
3. Arrange the project directory as in Section 1. Copy the Lean sources and remove every module outside the import closure of `<Name>.lean`.
4. Build the correspondence. For each numbered result of main.tex, find the Lean declaration, read its hypotheses and conclusion against the printed statement, and mark it `[exact]`, `[variant]`, or `[text]`. Matching names is not enough.
5. Write REVIEW.md, following the definitions from the main theorems down to Lean and Mathlib vocabulary.
6. Read main.tex, README.md, REVIEW.md, Paper.lean, and the Lean comments in full against Section 3, and correct them. In Lean files change comments and docstrings only. A search for words such as review, verified, checked, not yet, human, recorded, sent, internal, TODO, copy, skeleton, provisional, page, draft helps, but the reading is the check. From `lean/`, `grep -rnE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake . ../Paper.lean` finds nothing.
7. Build in an empty `lean/.lake` (or let CI build on a branch) and compile `Paper.lean`. Every command exits with status 0. Linter warnings are acceptable; errors are not.
8. A reader who took no part in the work reads REVIEW.md Sections 1–3 against the paper and confirms that the formal statements and definitions say what the paper claims.
9. The author approves the final version. Then merge, push, and create the tag `<name>-v<N>`; the date in the README is the date of the tag.
