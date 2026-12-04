```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, gcd
from time import monotonic

def crosses(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b

edges=list(combinations(range(7),2))
diag=[(a,b) for a,b in edges if b>a+1 and (a,b)!=(0,6)]
seeds=[t for t in combinations(diag,4) if not any(crosses(e,f) for e,f in combinations(t,2))]
assert len(seeds)==42
U=[256**j for j in range(4)]
bias=128*sum(U)
def coord(e,j): return ((e+bias)//U[j])%256-128
def unpack(e): return tuple(coord(e,j) for j in range(4))
one={0:1}
def mul(P,Q):
    out=defaultdict(int)
    for a,c in P.items():
        for b,d in Q.items(): out[a+b]+=c*d
    return dict(out)
def add(P,Q):
    out=P.copy()
    for b,d in Q.items(): out[b]=out.get(b,0)+d
    return out

@cache
def chart(t):
    @cache
    def p(i,j):
        if i>j: return p(j,i)
        if (i,j) not in diag: return one
        if (i,j) in t: return {U[t.index((i,j))]:1}
        a,b=next(f for f in t if crosses((i,j),f))
        num=add(mul(p(i,a),p(j,b)),mul(p(i,b),p(j,a)))
        return {e-U[t.index((a,b))]:v for e,v in num.items()}
    for a,b,c,d in combinations(range(7),4):
        assert mul(p(a,c),p(b,d))==add(mul(p(a,b),p(c,d)),mul(p(a,d),p(b,c)))
    assert all(abs(z)<=2 for i,j in edges for e in p(i,j) for z in unpack(e))
    return {f:p(*f) for f in edges}

def residuals(t,u,E):
    fs=[f for f in diag if f not in t and not f[0]<u<f[1]]
    P=chart(t)
    def visit(prev,prod,i):
        yield prev,prod
        if len(prev)<E:
            for h in range(i,len(fs)):
                f=fs[h]
                if not any(crosses(f,g) for g in prev):
                    yield from visit(prev+(f,),mul(prod,P[f]),h)
    return visit((),one,0)

def regular(b):
    pos=[k for k,x in enumerate(b) if x]
    return (not pos or len(pos)==pos[-1]-pos[0]+1) and all(
        c*c>=l*r for l,c,r in zip(b,b[1:],b[2:]))

def criteria(D,E):
    assert 2*(D+E)<120
    start=monotonic()
    weights=tuple(comb(D,k) for k in range(D+1))
    pairs=[tuple((i,t-i) for i in range(t//2,max(-1,t-D-1),-1))
           for t in range(2*D+1)]
    def test(L,C,R):
        mid=pre=bmid=bpre=True
        for pp in pairs:
            h,j=pp[0]
            m=C[h]*C[j]; bm=m*weights[h]*weights[j]
            acc=bacc=0
            for i,j in pp:
                l=L[i]*R[j]; r=L[j]*R[i]
                w=weights[i]*weights[j]
                big=max(l,r)
                if big>m: mid=False
                if big*w>bm: bmid=False
                cc=C[i]*C[j]
                inc=cc-l if i==j else 2*cc-l-r
                acc+=inc; bacc+=inc*w
                if acc<0: pre=False
                if bacc<0: bpre=False
        return mid,pre,bmid,bpre

    A=set(); B=set(); seen=set(); status=Counter()
    nside=ngap=0; ex=None; largest=0; spread_ex=None
    for t in seeds:
        P=chart(t)
        dirs=[j for j,(a,b) in enumerate(t) if (a+b)%2]
        for u in range(1,6):
            up=[one]; vp=[one]
            for k in range(D):
                up.append(mul(up[-1],P[0,u])); vp.append(mul(vp[-1],P[u,6]))
            H=[mul(up[k],vp[D-k]) for k in range(D+1)]
            for L,F in residuals(t,u,E):
                nside+=1
                col={}
                for k,h in enumerate(H):
                    for e,v in mul(h,F).items():
                        if e not in col: col[e]=[0]*(D+1)
                        col[e][k]=v
                for r in col.values():
                    g=gcd(*r); B.add(tuple(x//g for x in r))
                for j in dirs:
                    lines=defaultdict(dict)
                    for e,r in col.items():
                        q=coord(e,j); lines[e-q*U[j]][q]=r
                    for e,line in lines.items():
                        q0,q1=min(line),max(line)
                        if q1-q0<2: continue
                        g=gcd(*(gcd(*r) for r in line.values()))
                        z=(0,)*(D+1)
                        a=tuple(tuple(v//g for v in line.get(q,z)) for q in range(q0,q1+1))
                        if a in A: continue
                        A.add(a)
                        masks=[sum(1<<q for q,r in enumerate(a) if r[k]) for k in range(D+1)]
                        holes=False
                        for i in range(D+1):
                            m=0
                            for b in masks[i:]:
                                m|=b
                                if m & (m+(m&-m)): holes=True
                        ngap+=holes
                        modes=[]
                        for k in range(D+1):
                            vals=[r[k] for r in a]; mx=max(vals)
                            if mx:
                                modes.append((vals.index(mx),len(vals)-1-vals[::-1].index(mx)))
                        spread=max(0,max(lo for lo,hi in modes)-min(hi for lo,hi in modes))
                        if spread>largest:
                            largest=spread
                            spread_ex=(t,u,L,j,unpack(e),q0,g,a)
                        for tr in zip(a,a[1:],a[2:]):
                            if tr in seen: continue
                            seen.add(tr); s=test(*tr); status[s]+=1
                            if not (s[2] or s[3]) and ex is None:
                                ex=(t,u,L,j,unpack(e),q0,g,a,tr)
    print(dict(D=D,E=E,side_cases=nside,distinct_A=len(A),distinct_B=len(B),
               nonregular_B=sum(not regular(b) for b in B),interval_mask_gap_rows=ngap,
               distinct_triples=len(seen),raw_midpoint_fail=sum(n for s,n in status.items() if not s[0]),
               raw_prefix_fail=sum(n for s,n in status.items() if not s[1]),
               binomial_midpoint_fail=sum(n for s,n in status.items() if not s[2]),
               binomial_prefix_fail=sum(n for s,n in status.items() if not s[3]),
               fail_both_weighted_tests=sum(n for s,n in status.items() if not(s[2] or s[3])),
               max_mode_separation=largest,seconds=round(monotonic()-start,1)),flush=True)
    print("first unresolved",ex,"mode separation witness",spread_ex,flush=True)

for d,e in [(2,2),(3,2),(4,2),(3,3)]:
    criteria(d,e)
```
