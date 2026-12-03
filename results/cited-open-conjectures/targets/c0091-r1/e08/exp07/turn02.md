```python
from itertools import product
from collections import Counter
from random import Random

# If w is even, give column x the pair {2*(x%2), 2*(x%2)+1},
# using its first colour on S and its second on N. The diagonal and
# vertical neighbours have the same colour, the horizontal one does not.
# For odd w try repairing just two consecutive columns. The remaining
# odd number of columns alternate palettes and expose {0,1} at BOTH ends.
# A repaired port facing either regular column must therefore use {2,3}.
P = range(4)
pairs = [(a,b) for a in P for b in P if a != b]
states = list(product(pairs,repeat=2))
idx = {s:i for i,s in enumerate(states)}
def bitindices(b):
    while b:
        d = b & -b
        yield d.bit_length()-1
        b -= d

# A row symbol is (flip0,flip1,left external colour,right external colour).
# State on a horizontal cut records (north below, south above) in each
# repair column. Each transition checks all four actual neighbourhoods.
symbols = list(product(range(2),repeat=4))
def relation(sym):
    f,g,l,r = sym
    # right triangle is S (0) when unflipped; otherwise N (1).
    L, I, J, R = 1-f, f, 2+1-g, 2+g
    rows = [0]*len(states)
    for c in product(P,repeat=4):
        if c[0]==c[1] or c[2]==c[3] or c[I]==c[J]:
            continue
        if c[L]<2 or c[R]<2:
            continue
        h = [None]*4
        h[L],h[I],h[J],h[R] = l,c[J],c[I],r
        opts = [[z for z in P if z!=c[i] and
                 len({c[i^1],h[i],z})==2] for i in range(4)]
        for a,b,d,e in product(*opts):
            p = idx[((a,c[0]),(d,c[2]))]
            q = idx[((c[1],b),(c[3],e))]
            rows[p] |= 1<<q
    return tuple(rows)
rels = list(map(relation,symbols))
def compose(A,B):
    # Table lookup for each 8-bit chunk of a set of intermediate states.
    tab = tables[B]
    def image(s):
        out = 0
        while s:
            d = s & -s
            j = (d.bit_length()-1)//8
            x = (s>>(8*j)) & 255
            out |= tab[j][x]
            s ^= x<<(8*j)
        return out
    cache = {s:image(s) for s in set(A)}
    return tuple(cache[s] for s in A)
def table(B):
    arr = []
    for j in range(0,len(B),8):
        t = [0]
        for b in B[j:j+8]:
            t += [a|b for a in t]
        arr.append(t)
    return arr
tables = {B:table(B) for B in rels}
def closes(A):
    return any(s>>i & 1 for i,s in enumerate(A))
def check(word):
    A = rels[word[0]]
    for i in word[1:]:
        A = compose(A,rels[i])
    return closes(A)
print("two-column repair: row-relation sizes",
      sorted(Counter(sum(b.bit_count() for b in A) for A in rels).items()))
for k in (1,2,3):
    fails = [word for word in product(range(16),repeat=k) if not check(word)]
    print("height",k,"words",16**k,"failed fixed-boundary repair",len(fails),
          "first symbols",[symbols[i] for i in fails[0]] if fails else None,flush=True)

# Exhaust rows on actual small odd tori, or sample larger odd tori.
# Count failures of *all* two-column placements, in both coordinate
# directions and for all allowed exterior palette phases. Transposition
# preserves the flip bit (the SW-NE diagonal is fixed).
def repairable(a,verify=False):
    for mat in (a, list(zip(*a))):
        h,w = len(mat),len(mat[0])
        for x in range(w):
            for ph in ((0,0),(1,0),(0,1),(1,1)) if w>3 else ((0,0),(1,1)):
                word = []
                for row in mat:
                    lf,f,g,rf = (row[(x+i)%w] for i in (-1,0,1,2))
                    # Right port of left regular column has type lf;
                    # left port of right regular column has type 1-rf.
                    word.append(8*f+4*g+2*(lf^ph[0])+(1^rf^ph[1]))
                if check(word):
                    if verify:
                        # Recover a cyclic boundary-state path and expand it
                        # to a colouring of the original triangles.
                        A = rels[word[0]]
                        for i in word[1:]:
                            A = compose(A,rels[i])
                        start = next(i for i,b in enumerate(A) if b>>i&1)
                        parents = []
                        S = {start}
                        for i in word:
                            par = {v:u for u in S for v in bitindices(rels[i][u])}
                            parents.append(par)
                            S = set(par)
                        cuts = [start]
                        for par in parents[::-1]:
                            cuts.append(par[cuts[-1]])
                        cuts.reverse()
                        c = {}
                        for y in range(h):
                            for j in range(w):
                                k = (x+j)%w
                                if j<2:
                                    c[k,y,0] = states[cuts[y]][j][1]
                                    c[k,y,1] = states[cuts[y+1]][j][0]
                                else:
                                    phase = ph[1] if j==2 else ph[0] if j==w-1 else 0
                                    for t in (0,1):
                                        c[k,y,t] = 2*(j%2)+(t^phase)
                        for (k,y,t),v in c.items():
                            dx = 1 if t==mat[y][k] else -1
                            z = (k+dx)%w
                            ns = [c[k,y,1-t], c[k,(y+2*t-1)%h,1-t],
                                  c[z,y,(1-mat[y][z]) if dx==1 else mat[y][z]]]
                            assert v not in ns and len(set(ns))==2
                    return True
    return False

def pentpairs(a):
    h,w = len(a),len(a[0])
    def p(x,y): return (x%w,y%h)
    E = set()
    for y,row in enumerate(a):
        for x,f in enumerate(row):
            u,v,s,t = p(x,y),p(x+1,y),p(x,y+1),p(x+1,y+1)
            for i,j in [(u,v),(u,s),(v,s) if f else (u,t)]:
                E.add(tuple(sorted((i,j))))
    d = Counter(i for edge in E for i in edge)
    return sum(d[i]==d[j]==5 for i,j in E)

rng = Random(20261203)
for w,h,n in [(3,3,512),(3,5,450),(5,5,450),(5,7,450),(7,7,450),(5,15,450)]:
    result = Counter()
    first = None
    for z in range(n):
        mask = z if (w,h)==(3,3) else rng.getrandbits(w*h)
        a = [[mask>>(y*w+x)&1 for x in range(w)] for y in range(h)]
        if not pentpairs(a):
            result["no adjacent pentagons"] += 1
        elif repairable(a,verify=True):
            result["expanded zero-period repair"] += 1
        else:
            result["no two-column repair"] += 1
            if first is None: first = hex(mask)
    print((w,h),dict(result),"first nonrepairable mask",first,flush=True)
```
