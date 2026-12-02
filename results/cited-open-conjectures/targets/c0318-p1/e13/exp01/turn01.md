```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="ear_window_"))
module = work / "experiment.py"
module.write_text(r'''
from functools import cache
from math import comb, factorial
from time import monotonic

def cat(k):
    return comb(2*k, k)//(k+1)

def W(r, q):
    a = (r+1)*factorial(2*q+r-2)
    b = factorial(q-1)*factorial(q+r)
    assert a % b == 0
    return a//b

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

class Window:
    def __init__(self, w):
        self.w = w
        self.chords = [(i,j) for i in range(w) for j in range(i+2,w)]
        bit = {c:1<<k for k,c in enumerate(self.chords)}
        @cache
        def triang(i,j):
            if j-i <= 1:
                return (0,)
            return tuple(x|y|bit.get((i,k),0)|bit.get((k,j),0)
                         for k in range(i+1,j)
                         for x in triang(i,k) for y in triang(k,j))
        traces = triang(0,w)
        assert len(traces) == len(set(traces)) == cat(w-1) and 0 in traces
        self.m = sorted((x for x in traces if x),key=lambda x:(x.bit_count(),x))+[0]
        self.r = [w-1-x.bit_count() for x in self.m]
        self.all = (1<<len(self.m))-1
        self.nonempty = self.all ^ (1<<(len(self.m)-1))
        self.level = [0]*w
        self.col = [0]*len(bit)
        for i,(x,r) in enumerate(zip(self.m,self.r)):
            self.level[r] |= 1<<i
            for k in bits(x):
                self.col[k] |= 1<<i
        self.meet = []
        for x in self.m:
            v = 0
            for k in bits(x):
                v |= self.col[k]
            self.meet.append(v)

    def weights(self,n):
        if n is None:
            s = [(r+1)<<r for r in range(self.w)]
            o = [3*x for x in s]
        else:
            q = n-self.w
            s = [W(r,q-1) for r in range(self.w)]
            o = [W(r,q)-s[r] for r in range(self.w)]
        def weight(mask,a):
            return sum((mask&l).bit_count()*v for l,v in zip(self.level,a))
        if n is not None:
            assert weight(self.all,s)==cat(n-3)
            assert weight(self.all,o)+weight(self.all,s)==cat(n-2)
        assert all(o[r]>=o[r-1] for r in range(1,self.w))
        return s,o,weight

    def search(self,n,seconds):
        s,o,weight = self.weights(n)
        m,r,meet = self.m,self.r,self.meet
        total = weight(self.all,s)
        ear = self.col[self.chords.index((0,2))]
        Cstar = self.all
        for i in bits(ear):
            Cstar &= meet[i]
        assert Cstar == ear
        assert weight(ear,o)-weight(self.all^ear,s)==0
        print("w,n,traces,star budget,window-ear outsider gain and loss:",
              self.w,n,len(m),total,weight(ear,o),weight(self.all^ear,s),flush=True)
        clock = monotonic()
        nodes = bound = baseface = roots = 0
        def visit(P,C,debt,common,path):
            nonlocal nodes,bound,baseface,roots
            nodes += 1
            if debt<0:
                return (path,-debt)
            if nodes%128==0 and monotonic()-clock>seconds:
                raise TimeoutError
            if not P or weight(P,o)<=debt:
                bound += 1
                return
            # Any completion still having a common window chord h lies in the
            # two compatible chord stars e,h (Olarte et al., Theorem 1.10).
            avoid = None
            if common:
                cover = max((P & self.col[k] for k in bits(common)),key=int.bit_count)
                avoid = P^cover
                if not avoid:
                    baseface += 1
                    return
            # Cover a subset by classes of pairwise disjoint traces. At most
            # one reward per class; the first has maximum reward.
            rest,budget = P,debt
            while rest:
                i=(rest&-rest).bit_length()-1
                v=o[r[i]]
                if v>budget:
                    break
                budget-=v
                choices=rest
                while choices:
                    b=choices&-choices
                    j=b.bit_length()-1
                    rest ^= b
                    choices &= ~meet[j]
            if not rest:
                bound += 1
                return
            if avoid is not None and avoid.bit_count()<rest.bit_count():
                rest=avoid
            for i in bits(rest):
                if not path:
                    roots+=1
                P ^= 1<<i
                C1=C&meet[i]
                d1=debt + weight(C^C1,s) - o[r[i]]
                hit=visit(P&meet[i],C1,d1,common&m[i],path+(i,))
                if hit is not None:
                    return hit
        try:
            hit=visit(self.nonempty,self.all,0,(1<<len(self.col))-1,())
            status="exhausted" if hit is None else "HIT"
        except TimeoutError:
            hit=None
            status="partial"
        print(status,"nodes",nodes,"root branches entered",roots,
              "weight prunes",bound,"two-star prunes",baseface,
              "seconds",round(monotonic()-clock,2),flush=True)
        if hit:
            ids,g=hit
            print("masks", [hex(m[i]) for i in ids],"gain",g,flush=True)
            assert all(m[i]&m[j] for t,i in enumerate(ids) for j in ids[:t])
            if n is None:
                for finite in range(16,10001):
                    sf,of,wt=self.weights(finite)
                    C=self.all
                    for i in ids:
                        C &= meet[i]
                    G=sum(of[r[i]] for i in ids)-wt(self.all^C,sf)
                    if G>0:
                        print("finite certificate",finite,G,flush=True)
                        break
            return hit
''')
print("Reusable module:", module, flush=True)
import sys
sys.path.insert(0,str(work))
from experiment import Window
windows = [Window(9), Window(10)]
for n in (16,None):
    for win in windows:
        win.search(n,45)
```
