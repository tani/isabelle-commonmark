ISABELLE ?= isabelle
PYTHON ?= python3
SCALA_HOME ?= $(shell $(ISABELLE) getenv -b SCALA_HOME)
JAR := build/CommonMark-HOL.jar
CODE := generated/code

.PHONY: proof browse jar test bench paper notation

proof:
	$(ISABELLE) build -o parallel_proofs=0 -e -D .

browse:
	$(ISABELLE) build -o parallel_proofs=0 -P build/html -D .

jar: $(JAR)

$(JAR): cli/Main.scala cli/UnicodeTables.scala cli/Unicode.txt $(CODE)/CommonMark.scala tools/package.py LICENSE NOTICE $(wildcard licenses/*.txt)
	SCALA_HOME="$(SCALA_HOME)" $(PYTHON) tools/package.py

build/check.jar: test/Check.scala cli/Main.scala cli/UnicodeTables.scala $(CODE)/CommonMark.scala $(CODE)/BoundedDoc.scala $(CODE)/LinearTape.scala
	mkdir -p build
	"$(SCALA_HOME)/bin/scalac" -no-indent -d $@ $^

test: $(JAR) build/check.jar
	$(PYTHON) test/check.py

bench: $(JAR)
	$(PYTHON) tools/bench.py

paper: proof
	mkdir -p build/paper
	$(PYTHON) paper/generate.py
	cd build/paper && pdflatex -halt-on-error -interaction=nonstopmode CommonMark-LBT-Extended.tex
	cd build/paper && pdflatex -halt-on-error -interaction=nonstopmode CommonMark-LBT-Extended.tex

notation: docs/notation.tex generated/paper/grammar.tex generated/paper/typing.tex
	mkdir -p build
	pdflatex -halt-on-error -interaction=nonstopmode -output-directory=build docs/notation.tex

SCALA_CLI ?= scala-cli
PAGES := build/pages

.PHONY: web web-test
web: $(PAGES)/parser.js
	cp web/demo.html web/style.css web/app.js web/worker.js cli/Unicode.txt LICENSE NOTICE $(PAGES)/
	mkdir -p $(PAGES)/licenses
	cp licenses/*.txt $(PAGES)/licenses/

$(PAGES)/parser.js: web/Demo.scala cli/UnicodeTables.scala $(CODE)/CommonMark.scala Makefile
	mkdir -p $(PAGES)
	$(SCALA_CLI) --power package $(filter %.scala,$^) --server=false --js \
		--js-module-kind esmodule --js-cli-on-jvm --js-mode fast --force -o $@

web-test: web
	node web/check.mjs

.PHONY: site site-docs
site: site-docs
	$(MAKE) web-test

site-docs: paper
	$(MAKE) browse notation
	$(PYTHON) web/site.py
