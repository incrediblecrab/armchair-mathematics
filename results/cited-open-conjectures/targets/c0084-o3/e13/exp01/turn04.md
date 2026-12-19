```python
import itertools as it, numpy as np, time
from collections import Counter
T0=time.monotonic()
E=(1,2,3); O=(0,0,0)
def act(g,p): return tuple(p[i-1] if i>0 else -p[-1-i] for i in g)
def inv(g): return tuple(g.index(i)+1 if i in g else -1-g.index(-i) for i in E)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def pos(r): return next(i for i in r if i)>0
signs=list(it.product((-1,1),repeat=3))
G=sorted(tuple(a*b for a,b in zip(p,s)) for p in it.permutations(E) for s in signs)
gi={g:i for i,g in enumerate(G)}
R=[r for r in it.product((-1,0,1),repeat=3) if r!=O]; ri={r:i for i,r in enumerate(R)}
A=[r for r in R if pos(r) and dot(r,r)<=2]
S=[((1,1,0),(-2,-1,3)),(O,(2,1,3)),(O,(1,3,2)),(O,(1,2,-3))]
def mirror(a):
    b=tuple(2*i//dot(a,a) for i in a)
    return b,tuple(next((j+1)*v for j in range(3) if (v:=int(i==j)-b[i]*a[j])) for i in range(3))
mir=[mirror(a) for a in A]
neg=[[int(not pos(act(inv(g),a))) for a in A] for g in G]
def length(p,g): return sum(abs(dot(a,p)-e) for a,e in zip(A,neg[gi[g]]))
def word(p,g):
    out=[]
    while (l:=length(p,g)):
        for s,(b,f) in enumerate(S):
            z=tuple(x+y for x,y in zip(b,act(f,p))); h=act(f,g)
            if length(z,h)==l-1:
                out.append(s); p,g=z,h; break
        else: raise AssertionError
    return out
trans=np.array([[ri[act(g,r)] for r in R] for g in G])
sg=np.array([[gi[act(f,g)] for g in G] for _,f in S])
sc=np.array([[dot(b,r) for r in R] for b,_ in S])
def support(wd):
    h=np.full((48,26),-10000); h[gi[E]]=0
    for s in reversed(wd):
        t=h[sg[s][:,None],trans[gi[S[s][1]]][None,:]]
        h=np.maximum(h,np.where(t==-10000,t,t+sc[s]))
    assert h.min()>-10000
    return h-6
old={E,*[f for _,f in S[1:]]}
V=[tuple(d*(i==j) for j in range(3)) for i in range(3) for d in (-2,2)]
def ic(v,h): return act(inv(h),tuple(-i for i in v)),inv(h)
reps=[(v,h) for v in V for h in G if h not in old and (v,h)<=ic(v,h)]
words=[word(tuple(3*i for i in v),g) for v,g in reps]
L=np.array([len(w)-30 for w in words],np.int16)
H=np.stack([support(w) for w in words]).astype(np.int8)
tr=trans[[gi[tuple(a*b for a,b in zip(E,s))] for s in signs]]
rows,ix=np.unique(H[:,:,tr].reshape(-1,26),axis=0,return_inverse=True)
ix=ix.reshape(len(reps),48,8)
assert rows.min()==-4 and rows.max()==0

# d=n-||p||_1/2. For d>=5, all orthogonal inequalities pass,
# corrections at both endpoints are >=-2, and q>=8d+9-36-max(L)>0.
# For d<=4 the nominal width in direction b is 1+2d+sum_{b_i!=0} u_i.
# Endpoint corrections depend only on u_i clipped at 4: residuals
# are nonnegative integral linear forms, offsets in [-4,0], and
# there is always a zero-residual slope-two constraint.
# Actual width is truncated below at 0, so its LOSS from nominal
# stabilizes when any contributing u_i>=7 (the two losses total <=8).
# If an orthogonal constraint fails, the whole width is lost. For
# a feasible x this cannot involve a contributing u_i>=7: increasing
# it indefinitely by twos preserves feasibility and that failure, and
# would make q negative since all nine directional losses are >=0.
K=7
grid=np.array(list(it.product(range(5),*([range(K+1)]*3))),np.int16)
d=grid[:,0]; u=grid[:,1:]; rr=np.array(R,np.int16); ar=np.array(A)
slack=2*d[:,None]+u@(1-rr).T
B=np.array([b for b,f in mir],np.int16)
fg=np.array([[gi[act(f,g)] for g in G] for b,f in mir])
def diri(b):
    return next(i for i,v in enumerate(B) if np.array_equal(b,v) or np.array_equal(b,-v))
dirs=np.array([[diri(b*s) for b in B] for s in np.array(signs)])
for b in np.vstack((B,-B)):
    m=rr@b; v=np.r_[1,(b<0).astype(int)]
    residual=np.column_stack((np.full(26,2),1-rr))-m[:,None]*v
    assert residual[m>0].min()>=0 and np.any((m==2)&(residual==0).all(axis=1))
    assert np.all(residual[m==1,0]==1)

# Precompute membership and mirror losses in capped orthant coordinates.
mem=np.empty((len(rows),len(d)),bool)
loss=np.empty((9,len(rows),len(d)),np.int8)
for start in range(0,len(rows),16):
    batch=rows[start:start+16]
    sl=(slack.T[None,:,:]+batch[:,:,None]).astype(np.int16)
    group=slice(start,start+len(batch))
    mem[group]=(sl>=0).all(axis=1)
    for i,b in enumerate(B):
        m=rr@b
        hi=(sl[:,m>0,:]//m[m>0,None]).min(axis=1)
        lo=(sl[:,m<0,:]//(-m[m<0,None])).min(axis=1)
        nominal=1+2*d+u[:,b!=0].sum(axis=1)
        waste=nominal-np.where((sl[:,m==0,:]>=0).all(axis=1),np.maximum(0,1+hi+lo),0)
        assert waste.min()>=0 and waste.max()<128
        loss[i,group]=waste

# Determine the smallest uniform cap for the three-way classification
# (outside, zero, positive). Include artificial odd-parity cells as a
# stronger test, but distinguish any artificial negative defect.
caps=Counter(); npats=set(); negactual=0; exc=Counter()
physical=((u==K).any(axis=1)|(((u.sum(axis=1)%2)==0)&(2*d+u.sum(axis=1)>=6)))
for iw in range(len(reps)):
    for si,s in enumerate(signs):
        ok=mem[ix[iw,:,si]]
        q=np.broadcast_to(8*d+9-L[iw],ok.shape).copy()
        for i,b in enumerate(B):
            q-=loss[dirs[si,i],ix[iw,fg[i],si]]
        negactual+=np.count_nonzero(ok&(q<0)&physical)
        cls=np.where(ok,np.sign(q),-2).astype(np.int8).reshape(48,5,8,8,8)
        cap=0
        for axis in (2,3,4):
            diff=np.diff(cls,axis=axis)!=0
            axes=tuple(i for i in range(5) if i!=axis)
            nz=np.flatnonzero(diff.any(axis=axes))
            if len(nz): cap=max(cap,int(nz[-1]+1))
        caps[cap]+=1
        for pat in cls:
            npats.add(pat.tobytes())
        for j in range(5):
            exc[j]+=np.count_nonzero((cls[:,j]==0)&physical.reshape(5,8,8,8)[j])
assert negactual==0
print("inverse representatives:",len(reps),"normalized support rows:",len(rows))
print("three-way classification cap histogram (top,orthant):",dict(sorted(caps.items())))
print("distinct (top,g,orthant) classification tables:",len(npats))
print("zero capped cells by shell d (orthant walls counted with multiplicity):",dict(exc))
print("unbounded positive interior bound: q >= 8*d -",36+int(L.max())-9)
print("seconds:",round(time.monotonic()-T0,2))
```
