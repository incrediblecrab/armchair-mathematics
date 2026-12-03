```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import Counter
import base64, zlib, tempfile, time
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))
def products(p,q,s=6):
    return [2*L(p+2*r,r)*L(q+2*s-2*r,s-r) for r in range(s+1)]
layers=[(a,b) for a in range(6) for b in range(6-a)]
H=np.array([8192,3172,1588,598,158,26,3172,968,370,112,22,
            1588,370,98,18,598,112,18,158,22,26],dtype=np.int64)
def weight(p,q):
    return tuple(C(p,a)*C(q,b) for a,b in layers)
def truncated(p,q):
    # This is ONLY a lower bound until backed by a verified coloring.
    return max(b-2*C(p,r)*C(q,6-r) for r,b in enumerate(products(p,q)))

# Reproduce exactly the 380 parameters not settled by elementary anchor caps.
P=np.array([[(s&((1<<j)-1)).bit_count() for j in range(14)]
            for s in range(8192)],dtype=np.int16)
K=P[:,-1]; peak=(2*P-np.arange(14)).max(axis=1)
ss=[]; ids=[]
for i,(a,b) in enumerate(layers):
    ix=np.flatnonzero(peak>=np.maximum(2*a,2*K+2*b-13))
    ss.extend(ix); ids.extend([i]*len(ix))
S=np.array(ss); ids=np.array(ids)
A,D=np.array(layers,dtype=np.int16)[ids].T
T=P[S].T; K=T[-1]; Z=13-np.arange(14)[:,None]-K+T
def rank_cap(a,b,k):
    t=max(2*a,2*k-13+2*b)
    if t>k: return 0
    if t<=max(0,2*k-13): return C(13,k)
    return max(sum(C(t+2*i,j)*C(13-t-2*i,k-j) for j in range(t+i,k+1))
               for i in range(min(k-t,(13-t)//2)+1))
G=np.array([[rank_cap(a,b,k) for k in range(14)] for a,b in layers])
ch=np.array([[C(n,i) for i in range(7)] for n in range(487)],dtype=np.int64)
ls=np.array([[L(n+2*i,i) for i in range(7)] for n in range(487)],dtype=np.int64)
pairs=np.array([(p,q) for q in range(2,487) for p in range(2,q+1)])
pp,qq=pairs.T
ww=np.column_stack([ch[pp,a]*ch[qq,b] for a,b in layers])
bb=(2*ls[pp]*ls[qq,::-1]).max(axis=1)
ok=ww@H>bb
pairs,ww,bb=pairs[ok],ww[ok],bb[ok]
pp,qq=pairs.T
still=np.zeros(len(pp),dtype=bool)
for u in range(6):
    for v in range(6):
        base=(A<=u)&(D<=v)&(K>=A+u)&(K<=13-D-v)
        for j in np.unique(K[base&(A==u)]):
            m=base&((A<u)|(K>=j))&(T[j]>=A+u)&(Z[j]>=D)
            for l in np.unique(K[m&(D==v)]):
                z=m&((D<v)|(K<=l))&(T[l]>=A)&(Z[l]>=D+v)
                if not ((z&(A==u)&(K==j)).any() and (z&(D==v)&(K==l)).any()):
                    continue
                count=np.bincount((14*ids+K)[z],minlength=294).reshape(-1,14)
                cap=np.minimum(H,np.minimum(G,count).sum(axis=1))
                still |= (pp>=u)&(qq>=v)&(ww@cap>bb)
pairs=[tuple(map(int,x)) for x in pairs[still]]
W=ww[still]; B=bb[still]
assert len(pairs)==380
index={t:i for i,t in enumerate(pairs)}

# Any clique has a layer-count vector z independent of the evaluation
# point p,q. Its polynomial at x,y may have zero coefficients there;
# discarding the zero-weight vertices leaves a feasible clique at x,y.
# Thus EACH certified whole-graph coloring supplies a globally usable
# linear inequality, not merely a bound at that one parameter pair.
rows=[]; rhs=[]; tags=[]; actual=[]
def add(tag,row,bound,verified):
    row=tuple(map(int,row)); bound=int(bound)
    if sum(x*int(y) for x,y in zip(row,H))<=bound:
        return
    rows.append(row); rhs.append(bound); tags.append(tag); actual.append(verified)

# No translated slack-11 result is used. Use only the already supplied
# slack <=9 results for translated layers (and Katona on the axes).
for u,v in layers:
    if u+v<2: continue
    for m in (0,1,2,3,5,8,13,22,36):
        for n in (0,1,2,3,5,8,13,22,36):
            x=m+2*u; y=n+2*v; s=6-u-v
            b=max(products(x,y,s)) if x*y else 2*L(max(x,y)+2*s,s)
            add(('shift',u,v,m,n),
                [C(m,a-u)*C(n,b0-v) for a,b0 in layers],b,True)
for y in (1,2,3,4,5,6,8,10,14,20,30,50):
    for x,y0 in ((1,y),(y,1)):
        add(('one',x,y0),weight(x,y0),2*L(max(x,y0)+12,6),True)
known={(2,2):17298,(2,4):34934,(3,7):112698,(6,8):279804,
       (3,4):46046,(4,5):81584,(12,16):3308334,(15,20):8210906}
def add_seed(p,q,ub,verified):
    for x,y in dict.fromkeys([(p,q),(q,p)]):
        add(('color',x,y),weight(x,y),ub,verified)
for (p,q),ub in known.items():
    assert ub==truncated(p,q)
    add_seed(p,q,ub,True)
print("actual initial row count, target count:",len(rows),len(pairs),flush=True)

# The LP proposes multipliers only. Every exclusion below uses a rounded
# nonnegative dual and a Python-integer residual charged to H.
den=1<<40
def matrices():
    return np.asarray(rows,dtype=float)*H[None,:]/np.array(rhs)[:,None]
def solve(i,mat):
    rr=linprog(-W[i].astype(float)*H/int(B[i]),A_ub=mat,
               b_ub=np.ones(len(mat)),bounds=(0,1),method='highs')
    assert rr.success,rr.message
    fl=-rr.ineqlin.marginals
    dual=[(int(t),int(round(float(fl[t])*int(B[i])*den/rhs[t])))
          for t in np.flatnonzero(fl>1e-12)]
    dual=[(t,v) for t,v in dual if v>0]
    fee=sum(v*rhs[t] for t,v in dual)
    rc=[max(0,den*int(w)-sum(v*rows[t][j] for t,v in dual))
        for j,w in enumerate(W[i])]
    return (fee+sum(int(h)*c for h,c in zip(H,rc)))//den,dual,rr.x

# After all inequalities currently justified have been used, plan a
# small number of extra flow jobs. Planned inequalities are explicitly
# labelled CONDITIONAL, never counted as completed graph searches.
remaining=set(range(len(pairs)))
certs={}; planned=[]; excluded_now=None
pred=np.array([truncated(*t) for t in pairs],dtype=np.int64)
pred_rows=W*H[None,:]/pred[:,None]
pred_rev=W[:,[layers.index((b,a)) for a,b in layers]]*H[None,:]/pred[:,None]
by_near=sorted(remaining,key=lambda i:(
    Fraction(max(products(*pairs[i]))-sorted(products(*pairs[i]))[-2],int(B[i])),pairs[i]))
for epoch in range(45):
    mat=matrices(); witnesses=[]; order=[]
    for i in by_near:
        if i not in remaining: continue
        ub,dual,x=solve(i,mat)
        if ub<=int(B[i]):
            certs[i]=(ub,dual)
        else:
            witnesses.append(x); order.append(i)
    remaining=set(order)
    if epoch==0:
        excluded_now=len(certs)
        print("380 whole-graph targets closed with existing exact bounds:",excluded_now,
              "left:",len(remaining),flush=True)
    if not order: break
    # Greedy hitting set of violating primal vectors. These vectors only
    # guide choice of seed; the primal floating point values certify nothing.
    prim=np.array(witnesses).T
    excess=np.maximum(pred_rows@prim,pred_rev@prim)-1
    choices=[i for i in range(len(pairs))
             if pairs[i] not in known and pairs[i] not in planned]
    hit=excess>1e-8
    for j,i in enumerate(order):
        if i in choices:
            hit[i,j]=True
    pending=np.ones(len(order),dtype=bool)
    fresh=[]
    while pending.any() and choices:
        n=hit[:,pending].sum(axis=1)
        ix=max(choices,key=lambda i:(int(n[i]),
               float(np.minimum(np.maximum(excess[i,pending],0),1).sum()),-i))
        if not n[ix]: break
        pending &= ~hit[ix]
        choices.remove(ix); fresh.append(ix)
    if not fresh:
        print("unresolved after all proposed rows; first:",[pairs[i] for i in order[:10]])
        break
    for i in fresh:
        planned.append(pairs[i]); add_seed(*pairs[i],int(pred[i]),False)
    print("planning epoch,open count,new (p,q,required coloring bound):",
          epoch,len(order),[(*pairs[i],int(pred[i])) for i in fresh],flush=True)
    if time.monotonic()-start>215: break

# For a final dual use only seed rows genuinely referenced in the
# integer reconstruction. Omitting unneeded planned jobs is safe.
need=Counter()
for i,(ub,terms) in certs.items():
    for t,_ in terms:
        if not actual[t]:
            _,x,y=tags[t]; need[tuple(sorted((x,y)))]+=1
print("unconditional closure from initial rows:",excluded_now,
      "complete duals including conditional:",len(certs),
      "planned seed jobs actually referenced:",len(need))
print("NEEDED FLOW JOBS (p,q,certify <=,number of dual occurrences):",
      [(p,q,truncated(p,q),n) for (p,q),n in need.most_common()])
# Some seeds can be certified at a LOOSER upper than their truncated
# product and still cover all consumers. Allocate slack independently
# across referenced terms, ensuring the combined increase is safe.
room={}
for i,(ub,terms) in certs.items():
    use=[(t,v) for t,v in terms if not actual[t]]
    for t,v in use:
        _,x,y=tags[t]; key=tuple(sorted((x,y)))
        extra=(int(B[i])-ub)*den//(len(use)*v)
        room[key]=min(room.get(key,10**40),extra)
print("sufficient simultaneous seed upper bounds:",
      [(p,q,truncated(p,q)+room[p,q]) for p,q in need])

# Save the actual dual table, including ALL row descriptions. The exact
# flow seeds already evidenced and those still required can be told apart.
buf=bytearray()
def put(z):
    z=int(z)
    while z>=128: buf.append((z&127)|128); z>>=7
    buf.append(z)
put(den); put(len(rows))
for tag,b,ok in zip(tags,rhs,actual):
    put({'shift':0,'one':1,'color':2}[tag[0]])
    for z in tag[1:]: put(z)
    put(b); put(int(ok))
put(len(certs))
for i,(ub,terms) in sorted(certs.items()):
    for z in (*pairs[i],ub,len(terms)): put(z)
    for t,v in terms: put(t); put(v)
blob=zlib.compress(buf,9)
with tempfile.NamedTemporaryFile(prefix="slack13-interpolation-",suffix=".zlib",delete=False) as out:
    out.write(blob); print("complete dual certificate table:",out.name,len(blob),"bytes")
if len(blob)<11000:
    print("zlib/base85:",base64.b85encode(blob).decode())
```
