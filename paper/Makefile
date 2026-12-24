# Official SIAM LaTeX2e build using unmodified `siamart251216.cls` and `siamplain.bst`.
# Searches `./siamart` first, system TeX Live next, and `./texfallback` ONLY as fallback
# for minimal TeX Live installations lacking `algorithm`/`cleveref`/`ntheorem`.
TEXENV = TEXINPUTS=".:./siamart::./texfallback:" BSTINPUTS=".:./siamart:"

.PHONY: pdf all clean

pdf:
	$(TEXENV) pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex
	$(TEXENV) bibtex manuscript
	$(TEXENV) pdflatex -interaction=nonstopmode -halt-on-error supplement.tex
	$(TEXENV) bibtex supplement
	$(TEXENV) pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex
	$(TEXENV) pdflatex -interaction=nonstopmode -halt-on-error supplement.tex
	$(TEXENV) pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex
	$(TEXENV) pdflatex -interaction=nonstopmode -halt-on-error supplement.tex
	$(TEXENV) pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex

all: pdf

clean:
	rm -f manuscript.aux manuscript.bbl manuscript.blg manuscript.log manuscript.out manuscript.toc manuscript.thm manuscript.pdf \
	      supplement.aux supplement.bbl supplement.blg supplement.log supplement.out supplement.toc supplement.thm supplement.pdf
