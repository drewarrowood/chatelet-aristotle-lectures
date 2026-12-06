import markdown,os,shutil,glob
css="""body{max-width:760px;margin:2em auto;padding:0 1em;font:17px/1.6 Georgia,serif;color:#222;background:#f4ecd8}
h1,h2{font-weight:normal}img{max-width:100%;border:1px solid #d8ccb0}a{color:#8b1e1e}code{font-size:90%}nav{font-size:90%;margin-bottom:2em}"""
mj='<script>MathJax={tex:{inlineMath:[["\\\\(","\\\\)"]]}}</script><script defer src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml.js"></script>'
T="Three Lectures in Answer to Aristotle"
os.makedirs('docs/plates',exist_ok=True)
for f in glob.glob('plates/*.png'): shutil.copy(f,'docs/plates/')
open('docs/style.css','w').write(css); open('docs/.nojekyll','w').write('')
def md(s): return markdown.markdown(s.replace('\\(','\\\\(').replace('\\)','\\\\)'),extensions=['extra'])
for f in sorted(glob.glob('lectures/*.md')):
    src=open(f).read(); slug=os.path.basename(f)[3:-3]; title=src.splitlines()[0].lstrip('# ')
    os.makedirs(f'docs/{slug}',exist_ok=True)
    open(f'docs/{slug}/index.html','w').write(f'<!doctype html><meta charset=utf-8><meta name=viewport content="width=device-width"><title>{title}</title><link rel=stylesheet href=../style.css>{mj}<nav><a href=../>{T}</a></nav>{md(src)}')
open('docs/index.html','w').write(f'<!doctype html><meta charset=utf-8><meta name=viewport content="width=device-width"><title>{T}</title><link rel=stylesheet href=style.css>{mj}'+md(open('README.md').read()))
