ISABELLE ?= isabelle
PYTHON ?= python3
SCALA_HOME ?= $(shell $(ISABELLE) getenv -b SCALA_HOME)
JAR := build/CommonMark-HOL.jar
CODE := generated/code

.PHONY: proof browse jar test bench paper notation

proof:
	$(ISABELLE) build -o parallel_proofs=0 -e -D .

browse: site-docs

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

.PHONY: typst-setup
typst-setup:
	ISABELLE="$(ISABELLE)" sh tools/setup-typst.sh

BOOK := build/book
paper:
	@component="$$($(ISABELLE) getenv -b ISABELLE_TYPST_HOME)"; \
	test -f "$$component/theories/Typst.thy" || { echo 'Run make typst-setup first'; exit 1; }; \
	mkdir -p $(BOOK)/theories $(BOOK)/document; \
	cp "$$component"/theories/* $(BOOK)/theories/ && \
	cp "$$component/THIRD_PARTY_NOTICES.txt" $(BOOK)/document/ && \
	cat "$$component/templates/style.css" paper/responsive.css > $(BOOK)/document/style.css
	cp paper/ROOT paper/Article.thy $(BOOK)/
	$(PYTHON) paper/generate.py "$$($(ISABELLE) getenv -b ISABELLE_HOME)"
	$(ISABELLE) build -o parallel_proofs=0 -e -d . -D $(BOOK)
	cp $(BOOK)/output/document.pdf build/paper.pdf
	cd $(BOOK)/output/document && $(PYTHON) -m zipfile -c ../../../paper.zip *.typ *.txt *.css *.json *.tsv *.sublime-syntax SHA256SUMS

notation:
	mkdir -p build
	typst compile docs/notation.typ build/notation.pdf

SCALA_CLI ?= scala-cli
PAGES := build/pages

.PHONY: web web-test
web: $(PAGES)/parser.js
	typst compile --features html web/demo.typ $(PAGES)/demo.html
	cp web/style.css web/app.js web/worker.js cli/Unicode.txt LICENSE NOTICE $(PAGES)/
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

site-docs: paper notation
	$(PYTHON) web/site.py
