"""Produce a Lean audit of the declarations in this release, in dependency order."""
import re,sys
from pathlib import Path
def decls(m):
    for s in Path(m+'.lean').read_text().splitlines():
        if s.startswith('namespace '): ns=s.split()[1]
        t=re.match(r'^(?:@\[.*?\] )?(private )?(?:noncomputable )?(?:protected )?(theorem|lemma|abbrev|def|structure) ([^ (:{\[]+)',s)
        if t:yield bool(t[1]),t[2],ns+'.'+t[3]
def audit(m,private):
    for hidden,k,n in decls(m):
        if private!=hidden:continue
        print('#check',n)
        if k in ('theorem','lemma'):print('#print axioms',n)
        elif n in ['Diameter102.Graph.'+x for x in ('Original','Full','Listed','count','Eligible','OneCycle','model','Four','S','T','printed')]+['Diameter102.optimum','Diameter102.Envelope','Diameter102.Wins']:print('#print',n)
if __name__=='__main__':
    if len(sys.argv)>1:
        audit(sys.argv[1],True)
    else:
        print('import Claim\nexample : Diameter102.Graph.Original := Diameter102.Graph.verified')
        for m in Path('modules.txt').read_text().split():audit(m,False)
