```python
from collections import defaultdict, Counter
from functools import cache

# Represent g by (X,Y)=4*g(1/2,1/4). Residues mod 8 recover its
# signed permutation; the remaining displacement recovers its translation.
E = (2, 1)
@cache
def length(p):
    X, Y = p
    return abs(X//4) + abs(Y//4) + abs((X-Y)//8) + abs((X+Y)//8)

@cache
def delta(r, s):
    du, dv = {'a': (4,0), 'b': (-1,1), 'c': (0,-2)}[s]
    return {2:du, 6:-du, 1:dv, 7:-dv}[r]

def step(p, s):
    X, Y = p
    return X + delta(X%8,s), Y + delta(Y%8,s)

def word(s, p=E):
    for h in s:
        p = step(p,h)
    return p

def maximal(p):
    return all(length(step(p,h)) < length(p) for h in 'ac')

def affine(p):
    # Output actual, unscaled affine map as two coordinate expressions.
    ans = []
    for z in p:
        lin, base = {2:('u',2), 6:('-u',-2), 1:('v',1), 7:('-v',-1)}[z%8]
        assert (z-base)%8 == 0
        ans.append(f'{lin}{(z-base)//4:+d}')
    return tuple(ans)

def append_layer(S, s, cutoff):
    B = S | {step(p,s) for p in S}
    return B if cutoff <= 0 else {p for p in B if length(p) >= cutoff}

def interval(topword, depth=None):
    B = {E}
    for r,s in enumerate(topword,1):
        B = append_layer(B,s,0 if depth is None else r-depth)
    return B

class Graph:
    def __init__(self,B,L,full):
        self.L = L
        self.B = B
        self.idx = [defaultdict(list) for _ in range(4)]
        for p in B:
            X,Y = p
            for d,k in zip(self.idx,((Y,X%8),(X,Y%8),(X+Y,X%8),(X-Y,X%8))):
                d[k].append(p)
        self.q = {}
        self.witness = {}
        for p in sorted(B,key=lambda p:(-length(p),p)):
            ns = list(self.neighbors(p))
            up = [z for z in ns if length(z)>length(p)]
            # Every one of the length(p) downward reflections is in I_w,
            # even if it is outside the stored top six layers.
            q = length(p) + len(up) - L
            assert q >= 0
            if full:
                assert len(ns) == L+q
            self.q[p] = q
            if q:
                self.witness[p] = p
            else:
                # Cover chains suffice to detect a positive vertex anywhere above p.
                for z in up:
                    if length(z)==length(p)+1 and z in self.witness:
                        self.witness[p] = self.witness[z]
                        break

    def neighbors(self,p):
        X,Y = p
        keys = ((Y,-X%8),(X,-Y%8),(X+Y,Y%8),(X-Y,-Y%8))
        for d,k in zip(self.idx,keys):
            yield from d.get(k,())

    def check(self,x):
        assert x in self.B and maximal(x)
        if self.q[x]:
            return 'positive_x'
        if x not in self.witness:
            return 'regular_above'
        if any(length(z)>length(x) and maximal(z) and self.q[z]>0
               for z in self.neighbors(x)):
            return 'caught_by_maximal_neighbor'
        return 'COUNTEREXAMPLE'

    def detail(self,x):
        up = sorted((z for z in self.neighbors(x) if length(z)>length(x)),
                    key=lambda z:(length(z),z))
        def row(z):
            return (affine(z),length(z),self.L+self.q[z])
        y = self.witness.get(x)
        return dict(x=row(x), positive=row(y) if y is not None else None,
                    upward_count=len(up),
                    maximal_upward=[row(z) for z in up if maximal(z)],
                    nonmaximal_positive=[row(z) for z in up if not maximal(z) and self.q[z]])

def run(mode,bound):
    U,V,P,Q = 'abcb','acbacb','babc','bacbac'
    stats = Counter()
    examples = {}
    tops = 0
    for L in range(bound+1):
        for m in range(L//4+1):
            if mode=='six':
                rem = L-2-4*m
                if rem<6 or rem%6: continue
                n = rem//6
                prefix = U*m+V*n
                topword = prefix+'ac'
                S = interval(prefix,6)
                # Exactly six deletions before the terminal ac, with reduced result.
                xs = {word('ac',p):(m,n) for p in S if length(p)==len(prefix)-6
                      and length(word('ac',p))==L-6}
                B = append_layer(append_layer(S,'a',L-7),'c',L-6)
            else:
                rem = L-6*m
                if m<1 or rem<0 or rem%4: continue
                n = rem//4
                topword = P*n+Q*m
                xs = {word(P*j+Q*i):(n,m,j,i) for j in range(n+1) for i in range(1,m+1)}
                B = interval(topword)
            w = word(topword)
            assert length(w)==L and maximal(w) and w in B
            tops += 1
            g = Graph(B,L,mode!='six')
            for x,param in sorted(xs.items()):
                result = g.check(x)
                stats[result] += 1
                if result=='COUNTEREXAMPLE' or (result=='caught_by_maximal_neighbor' and result not in examples):
                    detail = dict(params=param,w=affine(w),L=L,**g.detail(x))
                    if result=='COUNTEREXAMPLE':
                        print(mode,result,detail,flush=True)
                        return
                    examples[result] = detail
    print(mode,'length_bound',bound,'tops',tops,'distinct_pairs',sum(stats.values()),
          'classification',dict(stats),'first_near_miss',examples,flush=True)

run('six',64)
run('translations',64)
```
