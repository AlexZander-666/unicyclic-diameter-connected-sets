"""Check dependency revisions and validate ordered axiom lists, including multiline output."""
import json,re,subprocess,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from audit import decls
modules=Path('modules.txt').read_text().split()
assert set(modules)=={p.stem for p in Path('.').glob('*.lean')} and len(modules)==len(set(modules))
def check(raw,want):
    s=re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw)
    assert want==[n for n,_ in s] and len(set(want))==len(want), (set(want)-{n for n,_ in s},{n for n,_ in s}-set(want))
    for n,z in s:
        assert all(x.strip() in ('propext','Classical.choice','Quot.sound') for x in z.split(',')) if z else True,n
    print('Checked',len(s),'theorems')
if sys.argv[1]=='pins':
    for p in json.loads(Path('lake-manifest.json').read_text())['packages']:
        d=Path('.lake/packages')/p['name']
        sha=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()
        assert sha==p['rev']
        print(p['name'],sha)
elif sys.argv[1]=='audit':
    private=len(sys.argv)>3
    mods=[sys.argv[3]] if private else modules
    check(Path(sys.argv[2]).read_text(),[('_private._stdin.0.' if private else '')+n for m in mods for h,k,n in decls(m) if h==private and k in ('theorem','lemma')])
