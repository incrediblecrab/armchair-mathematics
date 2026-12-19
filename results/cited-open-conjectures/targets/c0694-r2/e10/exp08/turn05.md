```python
from itertools import permutations, combinations, product
from collections import Counter
import random
import numpy as np
from scipy.optimize import linear_sum_assignment

I=tuple(range(25)); N=I[:10]
K=(0,1,3,11,12); L=(2,4,6,7,14)
def prod(p,q): return tuple(q[x] for x in p)
def inv(p): return tuple(p.index(x) for x in range(len(p)))
def cycles(p):
    seen=set(); out=[]
    for x in range(len(p)):
        if x not in seen:
            c=[]
            while x not in seen:
                seen.add(x); c.append(x); x=p[x]
            if len(c)>1: out.append(c)
    return out
def length(p): return sum(len(c)-1 for c in cycles(p))
def embed(p,U):
    v=list(I)
    for i,x in enumerate(U): v[x]=U[p[i]]
    return tuple(v)
edges=list(combinations(I,2)); ei={e:i for i,e in enumerate(edges)}
T=[tuple(b if x==a else a if x==b else x for x in I) for a,b in edges]
ti={t:i for i,t in enumerate(T)}
A=[p for p in permutations(range(5)) if not length(p)%2]; ix={p:j for j,p in enumerate(A)}
J=[embed(a,K) for a in A]; Z=[embed(a,L) for a in A]
mt=np.array([[ix[prod(a,b)] for b in A] for a in A]); iv=[ix[inv(a)] for a in A]
diag=np.array([prod(j,z) for j,z in zip(J,Z)],dtype=np.uint8)
B=np.array([[prod(inv(j),t) for j in J] for t in T],dtype=np.uint8)
O=B[:,:,diag]
def tm(x,y): return (x%3*(y%3)-x//3*(y//3))%3+3*((x%3*(y//3)+x//3*(y%3))%3)
def pl(x,y): return (x%3+y%3)%3+3*((x//3+y//3)%3)
rec={x:next(y for y in range(1,9) if tm(x,y)==1) for x in range(1,9)}
frob=tuple(tm(tm(x,x),x) for x in range(9))+(9,)
M=set()
for a,b,c,d in product(range(9),repeat=4):
    if tm(a,d)==tm(b,c) or next(x for x in (a,b,c,d) if x)!=1: continue
    r=[]
    for x in N:
        n,e=(a,c) if x==9 else (pl(tm(a,x),b),pl(tm(c,x),d))
        r.append(tm(n,rec[e]) if e else 9)
    for p in (tuple(r),prod(frob,r)):
        if not length(p)%2: M.add(p)
by3={m[:3]:m for m in M}
def canon(w): return prod(by3[inv(w)[:3]],w)
cos=[N[:3]+p for p in permutations(N[3:]) if not length(N[:3]+p)%2]
star=[0,699,1621,2261,2256,1494,2084,1630,144,2485,2206,1086,197,250,323]
s0=list(map(int,"0,163,182,203,150,224,100,28,122,268,32,288,209,76,77,25,8,95,89,33,258,66,34,96,2,295,260,275,69,252,286,261,227,23,250,269,233,10,293,36,94,245,251,9,199,117,16,60,6,11,151,187,161,127,111,166,120,276,297,84,48,221,231,223,113,277,253,262,130,272,191,178,153,129,136,50,225,62,255,51,185,106,58,12,91,146,101,200,3,273,241,87,126,186,67,294,14,92,114,174,204,214,40,220,24,228,243,49,259,99,53,59,213,5,193,270,271,1,80,215,4,285,145,133,104,70,108,180,56,298,181,90,291,97,142,236,210,134,265,158,74,263,75,81,82,47,205,157,238,264,42,169,242,216,175,177,160,141,240,102,226,247,85,266,197,237,109,218,239,171,202,290,246,164,20,121,57,229,61,198,15,212,39,292,125,289,19,123,119,179,93,287,22,234,188,72,256,68,149,230,162,55,176,18,244,116,71,235,299,30,88,103,148,281,183,190,201,144,143,79,64,167,196,54,219,274,83,41,156,137,280,254,131,37,248,86,267,29,135,278,35,7,165,105,206,155,195,110,26,43,279,249,132,44,63,139,124,194,115,31,172,38,107,52,65,257,284,138,207,140,211,46,192,21,159,170,128,217,168,296,147,208,98,189,154,173,73,45,152,118,13,112,222,282,232,27,184,78,17,283".split(',')))
assert sorted(s0)==list(range(300))
V=I[15:]; ve=[i for i,(x,y) in enumerate(edges) if x>=15]
vt=[tuple(x-15 for x in T[i][15:]) for i in ve]
def down(p):
    return [ei[tuple(sorted(e))] for c in cycles(p) for e in combinations(c,2)]
def rels(b,c):
    return [prod(prod(inv(cos[b]),m),cos[c]) for m in M]
idx=np.arange(300)
G2=[(prod(j,z),mt[mt[i,idx%60],iv[k]]+60*(idx//60),length(j)+length(z))
    for i,j in enumerate(J) for k,z in enumerate(Z) if length(j)+length(z)<=2]
def cross(b,c,old):
    # For equal phases, old slot = (g_old^-1 g_new) acting on new slot.
    # Record all length-two center conflicts and all length-zero mandatory merges.
    rs=[(embed(r,V),length(r)) for r in rels(b,c) if length(r)<=4]
    assert all(l>=2 for _,l in rs)
    ban=np.zeros((300,300),bool); pins=[]
    for d,act,dl in G2:
        bad=np.zeros_like(ban)
        for r,l in rs:
            if l+dl>4: continue
            w=prod(d,r)
            for i in (range(300) if l+dl==2 else down(w)):
                q=prod(T[i],w)
                if q in ti:
                    bad[i,:]=True
                    bad[i,ti[q]]=False if len(rs)==1 else bad[i,ti[q]]
                    pins.append((old.index(i),ti[q]))
                else:
                    bad[i,down(q)]=True
        ban |= bad[np.asarray(old)[act]]
    # Recompute the d=1 union exactly: a forced equality for one
    # relative may still conflict for another.
    bad=np.zeros_like(ban)
    for r,l in rs:
        for i in (range(300) if l==2 else down(r)):
            q=prod(T[i],r)
            if q in ti:
                bad[i,:ti[q]]=True
                bad[i,ti[q]+1:]=True
            else: bad[i,down(q)]=True
    # The first pass's d=1 contribution is replaced, not subtracted.
    # Rebuild the d!=1 terms, which necessarily have total length four.
    ban=bad[np.asarray(old)].copy()
    for d,act,dl in G2:
        if not dl: continue
        bad=np.zeros_like(ban)
        for r,l in rs:
            if l+dl!=4: continue
            w=prod(d,r)
            for i in down(w): bad[i,down(prod(T[i],w))]=True
        ban |= bad[np.asarray(old)[act]]
    return ban,pins

def internalpins(U,side):
    es=[i for i,(x,y) in enumerate(edges) if x in U and y in U]
    r=[]
    for t in es:
        q=prod(T[t],T[es[0]]) if side==0 else prod(T[es[0]],T[t])
        r.append(ix[tuple(U.index(q[x]) for x in U)])
    return es,r
IK,IL=internalpins(K,0),internalpins(L,1)
def patterns(E,side):
    es,r=E
    return [[(60*c+int(mt[j,v] if side==0 else mt[v,j]),t) for j,t in zip(r,es)]
            for c in range(5) for v in range(60)]
PK,PL=patterns(IK,0),patterns(IL,1)
def badpairs(s):
    out=[]
    for base in range(0,300,60):
        orb=O[s[base:base+60],np.arange(60)]
        for j in range(1,60):
            ds=np.count_nonzero(orb[:j]!=B[s[base+j],j],axis=2)
            out.extend((base+int(i),base+j) for i in np.flatnonzero(((ds>0)&(ds<=4)).any(axis=1)))
    return out
def safe(s,i,t,j):
    q=np.arange(i//60*60,(i//60+1)*60)
    q=q[(q!=i)&(q!=j)]
    d=np.count_nonzero(O[np.asarray(s)[q],q%60]!=B[t,i%60],axis=2)
    return not ((d>0)&(d<=4)).any()
def pinned_ok(pins,ban):
    return len(dict(pins))==len(set(pins))==len({t for j,t in pins}) and not any(ban[j,t] for j,t in pins)
rng=random.Random(250045)
nr=np.random.default_rng(250045)
tables={0:s0}
for c in star[1:]:
    ban=np.zeros((300,300),bool); vp=[]
    for b,old in tables.items():
        z,p=cross(b,c,old); ban|=z; vp.extend(p)
    vp=sorted(set(vp))
    if not pinned_ok(vp,ban):
        print("inconsistent old V pins",c,len(vp),flush=True); continue
    pk=[p for p in PK if pinned_ok(vp+p,ban)]
    pl0=[p for p in PL if pinned_ok(vp+p,ban)]
    found=False
    for attempt in range(5):
        if not pk or not pl0: break
        k=rng.choice(pk)
        ps=[p for p in pl0 if pinned_ok(vp+k+p,ban)]
        if not ps: continue
        pins=dict(vp+k+rng.choice(ps))
        free=sorted(set(range(300))-pins.keys())
        es=sorted(set(range(300))-set(pins.values()))
        cost=nr.integers(1,10000,size=(len(free),len(es)))+10**8*ban[np.ix_(free,es)]
        rr,cc=linear_sum_assignment(cost)
        if cost[rr,cc].max()>=10**8: continue
        s=[pins.get(j,-1) for j in range(300)]
        for i,e in zip(rr,cc): s[free[i]]=es[e]
        bad=badpairs(s)
        for step in range(40):
            if not bad: break
            u,v=rng.choice(bad); opts=[i for i in (u,v) if i not in pins]
            if not opts: break
            i=rng.choice(opts); js=free.copy(); rng.shuffle(js)
            for j in js:
                if i==j or ban[i,s[j]] or ban[j,s[i]]: continue
                if not safe(s,i,s[j],j) or not safe(s,j,s[i],i): continue
                if i//60==j//60:
                    d=np.count_nonzero(O[s[i],j%60]!=B[s[j],i%60],axis=1)
                    if ((d>0)&(d<=4)).any(): continue
                s[i],s[j]=s[j],s[i]; break
            else: break
            bad=badpairs(s)
        if not bad:
            assert sorted(s)==list(range(300)) and not ban[idx,s].any()
            assert all(s[j]==t for j,t in vp)
            tables[c]=s; found=True; break
    print("extension",c,"V pins",len(vp),"K,L templates",len(pk),len(pl0),"accepted",found,flush=True)
print("accepted",list(tables))
# Directly enumerate the quotient odd V cosets instead of counting
# multiway V merges by inclusion-exclusion.
vrows={canon(prod(cos[b],t)) for b in tables for t in vt}
nrows=len(tables)*42*3600*720
centers=(237*len(tables)+len(vrows))*42*3600*720
print("distinct V cosets",len(vrows),"complete odd rows",nrows,"centers",centers,"odd products",300*centers)
import hashlib
for b,s in tables.items(): print("table",b,hashlib.sha256(bytes(s0.index(e)%256 for e in s)).hexdigest(),
                                    np.array(s,dtype='<u2').tobytes().hex() if b else "turn 2")
```
