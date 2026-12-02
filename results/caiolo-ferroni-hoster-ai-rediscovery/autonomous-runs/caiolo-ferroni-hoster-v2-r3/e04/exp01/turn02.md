```python
from math import comb
from fractions import Fraction
from collections import Counter

R = 64
choose = [[comb(n,k) for k in range(n+1)] for n in range(R+1)]

# Evaluate polynomial recurrences at Q=2^b, then recover signed coefficients.
# An inverse-entry chain expansion in rank <=R on <=3R+1 points has
# coefficient l1 norm <= (3R+1)^R * 2^R * 2^R (maximal chains,
# their subchains, geometric weights). The orbit multiplicities in a
# Newton column add at most 8^R. Hence every digit is strictly below Q/2.
b = (R+2)*((3*R+1).bit_length()+6)
Q = 1 << b
mask = Q-1
def divide(v):
    a, rem = divmod(v,mask)
    assert rem == 0
    return a

def term(f, gap, inverse=False):
    a = (f << (b*(gap+int(inverse)))) - f
    return a if gap%2 else -a

def unpack(v,d):
    f = []
    for _ in range(d+1):
        a = v & mask
        if a >= Q//2:
            a -= Q
        f.append(a)
        v = (v-a) >> b
    assert v == 0
    return f

def gamma(f):
    d = len(f)-1
    assert f == f[::-1]
    g = []
    for i in range(d//2+1):
        g.append(f[i]-sum(c*choose[d-2*j][i-j] for j,c in enumerate(g)))
    return tuple(g)

B = [1]
for p in range(1,R+1):
    B.append(divide(sum(term(B[i]*choose[p][i],p-i,True)
                        for i in range(p))))

# T[t,j]: inverse W entry of tip + t full legs + j coloops.
T = {}
for n in range(R-1):
    for t in range(n+1):
        j = n-t
        if not t:
            T[t,j] = B[j+1]
            continue
        singles = [0]*(n+1)
        tipped = [0]*n
        for s in range(t+1):
            for l in range(j+1):
                q = s+l
                mult = choose[t][s]*choose[j][l]
                singles[q] += mult << s
                if q < n:
                    tipped[q] += mult*T[s,l]
        T[t,j] = divide(sum(term(B[q]*a,n+1-q,True)
                            for q,a in enumerate(singles))
                        + sum(term(a,n-q,True) for q,a in enumerate(tipped)))

def newton(r):
    L = (1 << (r-1))-1
    other = divide(sum(term(B[k]*choose[r][k],r-1-k,True)
                       for k in range(r-1)))
    keep, relaxed = [], []
    for j in range(r):
        outside = sum(term(B[k+j]*choose[r][k]*((1<<k)-1),r-k-j)
                      for k in range(1,min(r-2,r-1-j)+1))
        outside += sum(term(T[t,j]*choose[r][t],r-1-t-j)
                       for t in range(r-1-j))
        outside = divide(outside) + (L*other if j==0 else 0)
        inside = divide(sum(term(B[p]*choose[r][p-j],r-p)
                            for p in range(j,r)))
        keep.append(gamma(unpack(outside,r-1)))
        relaxed.append(gamma(unpack(outside+inside,r-1)))
    return keep,relaxed

def plus(g,e,h):
    return tuple(x+h*y for x,y in zip(g,e))

def eval_cleared(g,t):
    # All separators used here are negative dyadic rationals.
    a,v = t.numerator,t.denominator.bit_length()-1
    y = g[-1]
    for i,c in enumerate(reversed(g[:-1]),1):
        y = y*a + (c << (i*v))
    return y

def certificate(polys,r):
    polys = list(dict.fromkeys(p for p in polys if any(p)))
    assert polys
    d = (r-1)//2
    if not all(p[0]>0 and p[-1]>0 for p in polys):
        return None
    for density in (1,4,16,64):
        cuts = []
        for exp in range(-r-4,r+5):
            for j in range(density):
                t = Fraction(-((density+j)<<max(exp,0)),density<<max(-exp,0))
                sign = -1 if len(cuts)%2==0 else 1
                if all(sign*eval_cleared(p,t)>0 for p in polys):
                    cuts.append(t)
                    if len(cuts)==d-1:
                        return density,cuts
    return None

eul = [1]
stats = Counter()
misses = []
for r in range(2,R+1):
    ext = eul+[0]
    eul = [(i+1)*ext[i] + ((r-i)*ext[i-1] if i else 0)
           for i in range(r)]
    if r<7:
        continue
    L = (1<<(r-1))-1
    K,V = newton(r)
    e = gamma(eul)
    assert K[0][0] == (r-1)*(1<<(r-1))
    assert V[0] == plus(K[0],e,1)
    if r==7:
        assert K[0]==(384,20612,75611,17136)
        assert tuple(sum(comb(4,j)*K[j][i] for j in range(5))
                     for i in range(4))==(7427,453423,1911824,523640)
    objs = [p for line in (K,V) for p in
            (line[0],plus(line[0],e,L),*line[1:]) if any(p)]
    cert = certificate(objs,r)
    if cert is None:
        misses.append(r)
        print("no joint Newton certificate",r,flush=True)
        continue
    density,cuts = cert
    stats[density] += 1
    if r in (7,10,16,24,32,48,64):
        print("rank",r,"mesh",density,"terms",len(objs),
              "cuts",",".join(map(str,cuts)),flush=True)
        print("min signed cleared value at first and last cut:",
              min(-eval_cleared(p,cuts[0]) for p in objs),
              min((-1)**len(cuts)*eval_cleared(p,cuts[-1]) for p in objs),
              flush=True)
print("rank range",7,R,"success counts by mesh",dict(stats),
      "ranks needing follow-up",misses)
```
