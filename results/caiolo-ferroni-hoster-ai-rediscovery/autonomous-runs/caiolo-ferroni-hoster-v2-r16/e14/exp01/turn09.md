```python
from collections import defaultdict
from functools import cache
from math import comb

# Independent check of the flat classification and kernel inversion:
# enumerate actual GF(4) spans, then apply Definitions 2.8, 3.1, 2.4.
# No Gaussian counts, type multiplicities, or augmented-Chow recurrence.
def explicit_lattice(m,d,R):
    mask=((1<<(2*m))-1)//3
    def times_alpha(v):
        hi=(v>>1)&mask
        return hi | (((v^hi)&mask)<<1)
    mult=[tuple((0,v,times_alpha(v),v^times_alpha(v)))
          for v in range(1<<(2*m))]
    def normal(v):
        top=(v.bit_length()-1)//2*2
        return mult[v][(0,1,3,2)[v>>top]]
    pts=sorted({normal(v) for v in range(1,1<<(2*m))
                if (v & (mask<<1))==0 or v < (1<<(2*d))})
    full=(1<<len(pts))-1
    levels=[[0]]
    rk=[0]
    down=[{0}]
    # Each stored basis is echelon, with normalized descending pivots.
    layer={0:(0,())}
    for r in range(1,R):
        nxt={}
        for flat,(idx,rows) in layer.items():
            classes={}
            for i,v in enumerate(pts):
                if (flat>>i)&1: continue
                for shift,rs in rows:
                    v^=rs[(v>>shift)&3]
                assert v
                z=normal(v)
                classes[z]=classes.get(z,0)|(1<<i)
            for z,group in classes.items():
                key=flat|group
                if key not in nxt:
                    ni=len(rk)
                    rk.append(r)
                    down.append({ni})
                    piv=(z.bit_length()-1)//2*2
                    basis=tuple(sorted(rows+((piv,mult[z]),),reverse=True))
                    nxt[key]=(ni,basis)
                ni=nxt[key][0]
                down[ni].update(down[idx])
        levels.append([idx for idx,_ in nxt.values()])
        layer=nxt
    assert all(flat!=full for flat in layer)
    top=len(rk)
    rk.append(R)
    down.append(set(range(top+1)))
    levels.append([top])
    return len(pts),rk,down,[len(v) for v in levels]

def literal(rk,down):
    mu=[]
    H=[]
    for t,r in enumerate(rk):
        if not t:
            mu.append({0:1})
            H.append((1,))
            continue
        partial={}
        for w in down[t]:
            if w==t: continue
            for s,z in mu[w].items():
                if s not in partial:
                    partial[s]=[0]*(r-rk[s])
                partial[s][rk[w]-rk[s]]+=z
        col={t:1}
        out=[0]*r
        for s,rev in partial.items():
            g=r-rk[s]
            col[s]=-sum(rev)
            # rev followed by col[s] is x^g chi_st(1/x).
            # Division by x-1 gives negative prefix sums.
            den_sign=(-1)**(g+1)
            prefix=0
            for j,c in enumerate(rev):
                prefix+=c
                for i,y in enumerate(H[s]):
                    out[i+j]+=den_sign*prefix*y
        mu.append(col)
        H.append(tuple(out))
    assert H[-1]==H[-1][::-1]
    return H[-1]

def gamma(h):
    n=len(h)-1
    r=list(h)
    g=[]
    for i in range(n//2+1):
        a=r[i]
        g.append(a)
        for j in range(n-2*i+1):
            r[i+j]-=a*comb(n-2*i,j)
    assert not any(r)
    return tuple(g)

for m,d,R in [(5,4,5),(5,3,5),(6,2,5),(6,2,6)]:
    N,ranks,down,profile=explicit_lattice(m,d,R)
    h=literal(ranks,down)
    a,b,c=gamma(h)
    if (m,d)==(5,4): assert (a,b,c)==(65536,204352,31000)
    print("p=2, e=2, (m,d,R)",(m,d,R),"points",N,"rank counts",profile,
          "H* ascending",h,"gamma",(a,b,c),"Delta",b*b-4*a*c,flush=True)
```
