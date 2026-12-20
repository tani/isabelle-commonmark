ISABELLE ?= isabelle
PYTHON ?= python3
SCALA_HOME ?= $(shell $(ISABELLE) getenv -b SCALA_HOME)
JAR := build/CommonMark-HOL.jar
CODE := generated/code

.PHONY: proof browse jar test bench paper

proof:
	$(ISABELLE) build -o parallel_proofs=0 -e -D .

browse:
	$(ISABELLE) build -o parallel_proofs=0 -P build/html -D .

jar: $(JAR)

$(JAR): cli/Main.scala cli/Unicode.txt $(CODE)/CommonMark.scala tools/package.py LICENSE NOTICE $(wildcard licenses/*.txt)
	SCALA_HOME="$(SCALA_HOME)" $(PYTHON) tools/package.py

build/check.jar: test/Check.scala cli/Main.scala $(CODE)/CommonMark.scala $(CODE)/BoundedDoc.scala $(CODE)/LinearTape.scala
	mkdir -p build
	"$(SCALA_HOME)/bin/scalac" -no-indent -d $@ $^

test: $(JAR) build/check.jar
	$(PYTHON) test/check.py

bench: $(JAR)
	$(PYTHON) tools/bench.py

paper: docs/notation.tex generated/paper/grammar.tex generated/paper/typing.tex
	mkdir -p build
	pdflatex -halt-on-error -interaction=nonstopmode -output-directory=build docs/notation.tex
