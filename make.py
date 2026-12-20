"""Encode the two existing lists and the low-difference certificates for Lean."""
from collections import defaultdict
from pathlib import Path
import sys
D = (0,1,2,4,5,9,10,11,14,16,17,18,21,24,30,37,39,41,42,45,47)
R=55
H=R*R
def data(j):
    v=[int(x)-1 for x in Path('greedy'+j+'.txt').read_text().split()]
    if v!=sorted(set(v)):raise ValueError('input order')
    return v
a,b=map(data,'AB')
cols=defaultdict(lambda:([],[]))
for i,vs in enumerate([a,b]):
    for x in vs:cols[x%H][i].append(x//H)
def bank(rs):
    if not rs:return '.nil'
    j=len(rs)//2
    r=rs[j]
    return f'(.node {bank(rs[:j])} {r} {cols[r][0]} {cols[r][1]} {bank(rs[j+1:])})'
pairs={i*55+j for i in D for j in D}
lows=pairs|{x%H for x in a}
from functools import lru_cache
counts=[]
@lru_cache(None)
def cert(u,mode):
    lo=lows if mode<2 else pairs
    c=0
    z=0
    for r in range(H):
        if (u+r)%H in lo and (u+2*r)%H in lo and (u+(-1 if mode==1 else 3)*r)%H in lo:
            c+=r<<(12*z)
            z+=1
    counts.append(z)
    if z>160:raise ValueError('increase fuel')
    return c
out=Path('project/Record')
items=[f'⟨{x}, {cert(x%H,0)}, {cert(x%H,1)}, {cert(x%H,2)}⟩' for x in a]
n=int(sys.argv[1]) if len(sys.argv)>1 else 40
sep=',\n  '
groups=[f'batch{j//n}' for j in range(0,len(a),n)]
with open(out/'Data.lean','w') as f:
    def emit(s):print(s,file=f)
    emit('module\n\npublic import Record.Engine\n\n@[expose] public section\n\nnamespace Record\n')
    emit('set_option maxRecDepth 8192\nset_option maxHeartbeats 4000000')
    emit('def table : Bank := '+bank(sorted(cols)))
    for k,g in enumerate(groups):
        emit(f'def {g} : List Item := [\n  '+sep.join(items[n*k:n*(k+1)])+']')
    emit('def items : List Item := '+' ++ '.join(groups))
    emit('def lows := residues items')
    emit('def accepted := test table lows')
    emit('end Record')
with open(out/'Verify.lean','w') as f:
    def emit(s):print(s,file=f)
    emit('module\n\npublic import Record.Data\n\n@[expose] public section\n\nnamespace Record\nset_option maxRecDepth 16384\nset_option maxHeartbeats 100000000')
    for g in groups:
        emit(f'theorem ok_{g} : {g}.all accepted = true := by decide +kernel')
    emit('theorem all_checked : checked table items = true := by')
    emit('  change items.all accepted = true')
    emit('  simp only [items, List.all_append, '+', '.join('ok_'+g for g in groups)+', Bool.and_self]')
    emit('end Record')
S=10**20
fw=lambda x:S//(x+1)
fg=lambda x:0 if x<55 else S*55//(34*(x+1))+S*38555//(102136*(x+1)**2)+S*2370755365//(8495366072*(x+1)**3)
parts=[sum(map(fw,pairs)),sum(fg(x*55+i) for x in pairs for i in D),sum(fg(x)+3 for x in pairs),sum(map(fw,a)),sum(fw(x)+1 for x in b)]
bound=parts[0]+parts[1]-parts[2]+parts[3]-parts[4]
print('low counts max',max(counts),'parts',parts,'net scaled',bound)
if (bound-4441121944348*10**8)*55**96<=S*21**97*3:raise ValueError('margin')
with open(out/'Exact.lean','w') as f:
    def emit(s):print(s,file=f)
    emit('module\n\npublic import Record.Estimate\npublic import Record.Data\n\n@[expose] public section\n\nnamespace Record\nset_option maxRecDepth 16384\nset_option maxHeartbeats 50000000')
    expres=['evalW 2 fw','evalW 3 fg','evalW 2 (fun x => fg x+3)','total fw (extra items)','total (fun x => fw x+1) table.deletions']
    for k,(expr,val) in enumerate(zip(expres,parts)):
        emit(f'theorem part{k} : {expr} = {val} := by decide +kernel')
    emit('end Record')
print('batches',len(groups),'rows',len(a),len(b))
