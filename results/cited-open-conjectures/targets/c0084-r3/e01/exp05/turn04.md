```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product

# Independent check: greedy subword membership and explicit left mirrors.
E = (0,0,1,2)
V = [(i*s,j*t) for i,j in permutations((1,2))
                for s,t in product((1,-1),repeat=2)]
def step(h,k):
    A,B,i,j = h
    if k==0:
        return A+(i==1)-(i==-1),B+(i==2)-(i==-2),-i,j
    if k==1:
        return A,B,j,i
    return A,B,i,-j

def ell(h):
    A,B,i,j = h
    return (abs(2*A-(-1 in (i,j))) + abs(2*B-(-2 in (i,j))) +
            abs(A-B-(i in (-1,2))) + abs(A+B-(i<0)))

@cache
def peel(h,k):
    p = step(h,k)
    return p if ell(p)<ell(h) else h

@cache
def reverse_word(w):
    if w==E:
        return ()
    k = next(k for k in range(3) if peel(w,k)!=w)
    return (k,)+reverse_word(peel(w,k))

def below(h,w):
    # Right-to-left greedy recognition of a reduced subword for h.
    need = ell(h)
    word = reverse_word(w)
    left = len(word)
    for k in word:
        if not need or need>left:
            break
        p = peel(h,k)
        need -= (p!=h)
        h = p
        left -= 1
    return need==0

@cache
def cols(i,j):
    def sw(k):
        return (3-abs(k))*(1 if k>0 else -1)
    return ((-i if abs(i)==1 else i,-j if abs(j)==1 else j),
            (-i if abs(i)==2 else i,-j if abs(j)==2 else j),
            (sw(i),sw(j)),(-sw(i),-sw(j)))

def alternatives(h,L):
    A,B,i,j = h
    # ell(t_mu v) >= 4 max(|mu_1|,|mu_2|)-4.
    R = (L+4)//4
    for (dx,dy),(ii,jj) in zip(((1,0),(0,1),(1,-1),(1,1)),cols(i,j)):
        c = A if dx else B
        for k in range(-R-c,R-c+1):
            p = (A+k*dx,B+k*dy,ii,jj)
            n = ell(p)
            if n<=L:
                yield p,n

def tops(a,b):
    for v in V:
        g = (-a-1,b+1,*v)
        yield v,max((g,step(g,0)),key=ell)

def chunks(X):
    X = sorted(X)
    out = []
    for k in X:
        if out and out[-1][1]==k-1:
            out[-1] = out[-1][0],k
        else:
            out.append((k,k))
    return tuple(out)

first = {}
for sector,K in ((0,16),(1,20)):
    Z = defaultdict(lambda:defaultdict(set))
    signatures = defaultdict(Counter)
    hist = Counter()
    for m,d in product(range(K+1),repeat=2):
        a,b = (1+m+d,m) if sector==0 else (1+m,1+m+d)
        x = (-a,b,1,2)
        n = ell(x)
        W = list(tops(a,b))
        cand = list(alternatives(x,max(ell(w) for _,w in W)))
        assert sum(l<n for _,l in cand)==n
        for v,w in W:
            L = ell(w)
            up = [(p,l) for p,l in cand if n<l<=L and below(p,w)]
            qx = len(up)+n-L
            hist[qx] += 1
            if qx:
                continue
            Z[v][m].add(d)
            signatures[v][(L-n,tuple(sorted(l-n for p,l in up)))] += 1
            ex = (a+b,a,b,x,w)
            first[v] = min(first.get(v,ex),ex)
    print('sector',sector,'independent qx histogram',sorted(hist.items()))
    for v in sorted(Z):
        groups = defaultdict(list)
        for m in range(K+1):
            groups[chunks(Z[v][m])].append(m)
        print('v',v,'(m ranges,d ranges) at qx=0:',
              [(chunks(ms),ds) for ds,ms in groups.items()])
        print('  (depth, all upward rank jumps) at qx=0:',dict(signatures[v]))

# For a smallest regular example for each v, count the FULL degrees directly
# in [e,w], without the downward-neighbor identity or truncated layers.
for v,(_,a,b,x,w) in sorted(first.items()):
    ideal = {E}
    for k in reversed(reverse_word(w)):
        ideal |= {step(h,k) for h in ideal}
    interval = {h for h in ideal if below(x,h)}
    L = ell(w)
    degree = {h:sum(p in ideal for p,_ in alternatives(h,L)) for h in interval}
    assert set(degree.values())=={L}
    print('direct full-ideal check: a,b,v,w =',a,b,v,w,
          'lengths x,w =',ell(x),L,'|I_w| =',len(ideal),
          'interval rank sizes =',[sum(ell(h)==k for h in interval)
                                  for k in range(ell(x),L+1)],
          'full degree throughout =',L)
```
