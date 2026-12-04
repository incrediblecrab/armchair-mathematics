```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="tprop1_"))
src = r'''
from itertools import product
from collections import Counter
from time import monotonic

# A column entry is a signed magnitude tag: 0, 1 (low), or 2 (high).
COL = list(dict.fromkeys(tuple(sign*x for x in c)
                         for sign in (1,-1) for c in product(range(3),repeat=3)))

class Engine:
    # Each row has an interval with rational endpoints (numerator,denominator).
    # At (1,0) an affine deficit is evaluated by its slope at +infinity.
    def __init__(self, box, depth_bound=32):
        self.box = box
        bound = 1 + (2*depth_bound+3)*max(max(p,q) for row in box for p,q in row)
        W = bound.bit_length()+2
        O = 1 << (W-2)
        shifts = [9+W*k for k in range(6)]
        self.mark = sum(4 << (3*i) for i in range(3)) + sum((2*O)<<s for s in shifts)
        self.zero = sum(3 << (3*i) for i in range(3)) + sum(O<<s for s in shifts)
        self.depth_bound = depth_bound
        self.limit = {}
        # Lower fields encode MAX repair by bitwise AND: none=3, low=2, high=0.
        for r in product((3,2,0),repeat=3):
            idx = sum(x<<(3*i) for i,x in enumerate(r))
            b = sum(3<<(3*i) for i in range(3))
            for k,s in enumerate(shifts):
                p,q = box[k//2][k%2]
                b += (O + 3*{3:0,2:q,0:p}[r[k//2]]) << s
            self.limit[idx] = b | self.mark
        self.moves = []
        for c in COL:
            moves = []
            for j in range(3):
                delta, clear = 0, 0
                for i,x in enumerate(c):
                    for e,(p,q) in enumerate(box[i]):
                        v = (0,q,p)[abs(x)] * ((x>0)-(x<0))
                        delta += ((1-3*(i==j))*v) << shifts[2*i+e]
                    if (i==j and x<0) or (i!=j and x>0):
                        clear |= (1 if abs(x)==1 else 3) << (3*i)
                moves.append((delta,~clear))
            self.moves.append(moves)

    def step(self, F, c):
        mark,limit = self.mark,self.limit
        out = set()
        for delta,mask in self.moves[c]:
            for s in F:
                x = (s+delta)&mask
                if (limit[x&511]-x)&mark == mark:
                    out.add(x)
        return out

    def prune(self,F):
        keep = []
        m = self.mark
        for x in sorted(F):
            target = x|m
            if not any((target-y)&m == m for y in keep):
                keep.append(x)
        return tuple(keep)

    def replay(self,w):
        assert len(w)<=self.depth_bound
        F=(self.zero,)
        for c in w:
            F=self.prune(self.step(F,c))
        return F

    def covered(self,S,targets):
        m=self.mark
        for k,T in enumerate(targets):
            for t in T:                    # targets have guards pre-set
                for s in S:
                    if (t-s)&m == m:
                        break
                else:
                    break
            else:
                return k
        return -1

def search(box, seeds=((),), expand=True, cap=1500, seconds=60, depth=20):
    E=Engine(box,depth)
    words=[]; Fs=[]; targets=[]
    def add(w,F):
        assert F
        words.append(w); Fs.append(F)
        targets.append(tuple(x|E.mark for x in F))
    skipped=0
    for w in seeds:
        F=E.replay(w)
        if F: add(w,F)
        else: skipped+=1
    assert words[0]==()
    start=monotonic(); lost=0; examples=[]; checked=0; parent=0
    reason="closed"
    while parent<len(words):
        w,F=words[parent],Fs[parent]
        if len(w)>=depth:
            reason="depth cap"; break
        for c in range(len(COL)):
            if monotonic()-start>seconds:
                reason="time cap"; break
            S=E.step(F,c); checked+=1
            if E.covered(S,targets)>=0:
                continue
            lost+=1
            if len(examples)<2:
                examples.append(([COL[z] for z in w+(c,)],len(S)))
            if expand:
                if not S:
                    reason="empty box-uniform frontier"; break
                if len(words)>=cap:
                    reason="reference cap"; break
                add(w+(c,),E.prune(S))
        else:
            parent+=1
            continue
        break
    if reason=="closed" and not expand and lost:
        reason="uncovered edges"
    info=dict(status=reason,refs=len(words),depths=sorted(Counter(map(len,words)).items()),
              edges=checked,uncovered_when_checked=lost,skipped_seed_words=skipped,
              finished_parents=parent,examples=examples)
    return words,info
'''
(work/"engine.py").write_text(src)
ns={}
exec(src,ns)
search=ns["search"]
import json
pt=((3,2),(3,2))
base,info=search((pt,)*3,seconds=75)
print("workspace",work,flush=True)
print("regenerated 3/2 references:",info,flush=True)
(work/"base.json").write_text(json.dumps(base))
if info["status"]=="closed":
    for label,box in [
        ("independent [4/3,5/3]", (((4,3),(5,3)),)*3),
        ("independent [1,+infinity)", (((1,1),(1,0)),)*3),
        ("heterogeneous point (5/4,2,9)",tuple((x,x) for x in ((5,4),(2,1),(9,1)))),
    ]:
        _,out=search(box,base,expand=False,seconds=45)
        print(label,out,flush=True)
```
