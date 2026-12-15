# Breaking the Polynomial Barrier for the Log-Rank Conjecture

Run pdfLaTeX from the directory containing `main.tex`. A current TeX Live installation with AMS classes, Latin Modern, TikZ, booktabs, longtable, microtype, mathtools and hyperref suffices. The bibliography, diagram, tables and glyph mappings are included. There are no external figures, shell escapes or separate bibliography runs.

```sh
mkdir -p build
for pass in 1 2 3 4; do
  pdflatex -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
```

Check `build/main.log` for warnings. The last two passes should have identical table of contents, references and pagination. The article is `build/main.pdf`. The PDF in the release was built with pdfTeX. A different TeX installation can change line breaks and the file digest.

The human author, credited AI system, affiliation, email and acknowledgments are configurable near the top of `main.tex`. Empty optional fields are omitted. The Lean correspondence table in Section 25 uses paths relative to the accompanying verification repository.

The byline credits Sarim Sarfraz and GPT-6.3 Astra. The provenance note identifies the AI system and the respective human and automated contributions. Sarim Sarfraz is the human contact.

The article and sources are licensed under Apache-2.0. See LICENSE at the root of the repository or standalone source archive.
