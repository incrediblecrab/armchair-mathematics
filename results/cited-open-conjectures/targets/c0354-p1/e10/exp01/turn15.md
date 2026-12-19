```python
from math import comb, lcm
from functools import cache
from fractions import Fraction
from collections import Counter
import base64, zlib
import numpy as np
from sympy import Matrix

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

layers=[(a,b) for a in range(6) for b in range(6-a)]
H=(8192,3172,1588,598,158,26,3172,968,370,112,22,
   1588,370,98,18,598,112,18,158,22,26)

@cache
def weights(p,q):
    return tuple(C(p,a)*C(q,b) for a,b in layers)

def scores(p,q):
    return tuple(2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7))

def truncated(p,q):
    return max(b-2*C(p,r)*C(q,6-r) for r,b in enumerate(scores(p,q)))

def unpack(s):
    v=h=0
    for b in zlib.decompress(base64.b85decode(s)):
        v|=(b&127)<<h
        if b&128: h+=7
        else:
            yield v
            v=h=0
    assert h==0

# Replay just the first 57 templates. These use verified whole-graph
# colorings, not the transferred smaller-slack inequalities.
packed='c-kG2>2}jV427?xS?w7wt<yCjF>w<oftDRwO5y#V3QhjpqoegZSAW3_7O(+ZumgK=07q~I5r~0Uh=X`YfOIeh#=@#Pm<UtBEMOg+COvEgTf-)}fZ*UGqKEI%tL_mKQbg*|CFBh@8SQ|f<uioJnT7a_qN0%^6w!iWFcCzBiZB%^kyf>{By@;`$~IU{o;Q;H$Ma#xG9OMuXU%*#p1NoUzS;&$JJ1BmpcQyKo8DZF@8?R=1ua1>%3k%MU5=a$^)S2r@zgi1nCW4+F9EGV9<%_dJInRNbwjrxfCinr+D1#V94Frzg*WTX^bonL=^8RlJKrd;`r0mil_`NPVaDBjY^o#_K@I3$-_cSaHT!P0o*FHf&@Pt7S4=hB_08(tdPA;mxF`Ki9&T6S5|IJvNAB)*NUG!-g&El!qcA(+)W|p=EAGv3x0)(SQYhGq8nB(KI*Tnvz2$C*#k12}XNO#uYn!K^zg}Mdbg8esYXU`%zFmCy`1s}9Gl`EW8xEnrxW0M%@$$;#VyJx|eN&oB4@)xE1z+dO;r8*<=da(Ne@k+?;Sjyr{U1XyAOr'
it=unpack(packed)
tags=[]
for _ in range(next(it)):
    kind=next(it)
    tags.append((kind,*(next(it) for j in range(4 if kind==2 else 2))))
templates=[]
for _ in range(next(it)):
    n=next(it)
    templates.append((tuple(next(it) for j in range(n)),tuple(next(it) for j in range(n))))
assert next(it)==0 and next(it,None) is None and len(templates)==64
templates=templates[:57]
used=sorted({t for R,I in templates for t in R})
assert all(tags[t][0]==0 for t in used)

pairs=[]; bench=[]; W=[]
def rect(x,X,y,Y):
    X,y=min(X,Y),max(x,y)
    if x>X or y>Y: return
    if sum(c*h for c,h in zip(weights(X,Y),H))<=max(scores(x,y)): return
    if x==X and y==Y:
        pairs.append((x,y)); W.append(weights(x,y)); bench.append(max(scores(x,y)))
    elif X-x>=Y-y:
        m=(x+X)//2; rect(x,m,y,Y); rect(m+1,X,y,Y)
    else:
        m=(y+Y)//2; rect(x,X,y,m); rect(x,X,m+1,Y)
rect(2,486,2,486)
assert len(pairs)==3090
W=np.array(W,dtype=object); B=np.array(bench,dtype=object)
cap=np.array(H,dtype=object)
openmask=np.ones(len(W),dtype=bool)
forms=[]
for R,I in templates:
    V=np.array([weights(*tags[t][1:]) for t in R],dtype=object)
    cost=np.array([truncated(*tags[t][1:]) for t in R],dtype=object)
    inv=Matrix(V[:,I].tolist()).inv()
    den=lcm(*(int(x.q) for x in inv))
    num=np.array((den*inv).tolist(),dtype=object).astype(object)
    num=np.array([[int(x) for x in row] for row in num],dtype=object)
    idx=np.flatnonzero(openmask)
    y=np.maximum(0,W[idx][:,I]@num)
    fee=y@cost; residue=np.maximum(0,den*W[idx]-y@V)
    upper=(fee+residue@cap)//den
    openmask[idx[upper<=B[idx]]]=False
    forms.append((I,num,den,V,cost))
idx=np.flatnonzero(openmask)
assert len(idx)==124
print("solver-free global replay: rectangles left 3090, seed templates left",len(idx),
      "; unique unoriented colorings actually needed:",
      len({tuple(sorted(tags[t][1:])) for t in used}),flush=True)
print("remaining p:count:",sorted(Counter(pairs[i][0] for i in idx).items()))

# For these pairs try an anchor-only proof, first without any uniform
# complete-intersection bound or translated-layer inequality. A clique
# with maxima U,V has an anchor of middle rank j at a=U and of rank l
# at b=V. Replacing the two anchor traces by [j],[l] only raises their
# prefix paths; forgetting their other layer index only weakens the test.
d=13
P=np.array([[(s&((1<<j)-1)).bit_count() for j in range(14)]
            for s in range(8192)],dtype=np.int16)
K=P[:,-1]; peak=(2*P-np.arange(14)).max(axis=1)
ss=[]; grp=[]
for i,(a,b) in enumerate(layers):
    sel=np.flatnonzero(peak>=np.maximum(2*a,2*K+2*b-13))
    ss.extend(sel); grp.extend([i]*len(sel))
grp=np.array(grp); S=np.array(ss); P=P[S].T.copy(); K=P[-1]
A,D=np.array(layers,dtype=np.int16)[grp].T
Z=13-np.arange(14)[:,None]-K+P
masks=[]; keys=[]
for u in range(6):
    for v in range(6):
        base=(A<=u)&(D<=v)&(K>=A+u)&(K<=13-D-v)
        for jj in np.unique(K[base&(A==u)]):
            j=int(jj)
            rest=base&((A<u)|(K>=j))&(P[j]>=A+u)&(Z[j]>=D)
            for ll in np.unique(K[rest&(D==v)]):
                ell=int(ll)
                ok=rest&((D<v)|(K<=ell))&(P[ell]>=A)&(Z[ell]>=D+v)
                if not ((ok&(A==u)&(K==j)).any() and
                        (ok&(D==v)&(K==ell)).any()): continue
                masks.append(np.minimum(H,np.bincount(grp[ok],minlength=21)))
                keys.append((u,v,j,ell))
assert len(keys)==1329
masks=np.array(masks,dtype=np.int64)
# All surviving parameters are small enough for these exact int64
# dot products; bound their magnitude before using vectorization.
assert max(sum(int(c)*h for c,h in zip(W[i],H)) for i in idx)<2**63
pure_open=[]; misses=[]; gaps=[]; hist=Counter()
for i in idx:
    p,q=pairs[i]; w=W[i]; b=int(B[i])
    feasible=np.array([u<=p and v<=q for u,v,_,_ in keys])
    z=np.where(feasible,masks@w.astype(np.int64),0)
    if int(z.max())<=b:
        gaps.append((b-int(z.max()),p,q,b,int(z.max()),keys[int(z.argmax())]))
        hist['anchor counts only']+=1
        continue
    pure_open.append((p,q))
    # Charge the residual of each already verified seed dual to THIS
    # anchor's caps instead of H. No new coloring or LP solver is needed.
    for I,num,den,V,cost in forms:
        a=np.flatnonzero(z>b)
        if not len(a): break
        y=np.maximum(0,w[list(I)]@num)
        fee=int(y@cost); residual=np.maximum(0,den*w-y@V)
        ubs=np.array((fee+masks[a].astype(object)@residual)//den,dtype=np.int64)
        z[a]=np.minimum(z[a],ubs)
    if int(z.max())>b:
        misses.append((p,q,b,int(z.max()),keys[int(z.argmax())],int((z>b).sum())))
    else:
        hist['anchor counts + same seed templates']+=1
        gaps.append((b-int(z.max()),p,q,b,int(z.max()),keys[int(z.argmax())]))
print("pure anchor misses:",len(pure_open),pure_open[:24])
print("124-case replay counts:",dict(hist),"unresolved:",len(misses),
      "first misses p,q,B,upper,key,#anchors:",misses[:24])
print("tightest closures among 124 (B-U,p,q,B,U,key):",sorted(gaps)[:10])
print("unoriented seed list for the 57-template certificate:",
      sorted({tuple(sorted(tags[t][1:])) for t in used}))

# Prefer a still shorter replay if possible: try to cover every one of
# the 124 by one-row exact duals from a few NEW whole-graph points.
# No hypothetical coloring is credited: only report which additional
# bins would suffice to dispense with the anchor loop altogether.
sample=sorted({pairs[i] for i in idx} | {(30,40),(35,46),(25,33),(21,28)})
WT=W[idx].astype(np.int64); BT=B[idx].astype(np.int64)
def single_covered(p,q):
    v=np.array(weights(p,q),dtype=np.int64); cost=truncated(p,q)
    ans=np.zeros(len(idx),dtype=bool)
    # Minimum piecewise-linear objective occurs at lambda=W_j/v_j.
    # Check all signs exactly; all intermediates here are below int64.
    bound=int(WT.max())*max(int(v.max())*sum(H),cost)*2
    if bound>=2**63:
        vv=v.astype(object); wt=WT.astype(object)
    else: vv=v; wt=WT
    for j in np.flatnonzero(v):
        a=wt[:,j]; den=int(v[j])
        ub=a*cost+np.maximum(0,den*wt-a[:,None]*vv)@np.array(H)
        ans|=ub<den*(BT.astype(object)+1)
    return ans
cover={z:single_covered(*z) for z in sample}
need=np.ones(len(idx),dtype=bool); suggested=[]
while need.any():
    z=max(sample,key=lambda s:int((cover[s]&need).sum()))
    cnt=int((cover[z]&need).sum())
    if not cnt: break
    suggested.append((*z,truncated(*z),cnt))
    need&=~cover[z]
print("optional direct single-row replacement jobs (p,q,target,new pairs covered):",
      suggested,"still uncovered by that replacement:",int(need.sum()))
```
