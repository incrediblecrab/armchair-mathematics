```python
import itertools, time
from functools import lru_cache
from collections import defaultdict, Counter
import numpy as np
from pysat.solvers import Solver

# Represent a set of profiles by rectangles: fix the middle three triples
# (h1,v1,h2), and store bitsets of (h0,v0) and (v2,h3) at the two ends.
start=time.monotonic()
stop=start+258
T=list(itertools.product((1,2,3),repeat=3))
P=list(itertools.combinations(range(5),2))
O=list(itertools.product(range(10),repeat=3))
def bitindices(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b^=x
def bits(a):
    return int.from_bytes(np.packbits(a,bitorder='little').tobytes(),'little')
def band(h,v,k,small):
    for i in range(3):
        q=(i+1)%3
        if h[i]+v[q]==2 or k[i]+v[i]==2 or h[i]+k[i]+v[i]+v[q]==5: return False
        if small and (sum(h) in (3,5) or sum(k) in (3,5) or
            min(h[i]+sum(k)-k[i],k[i]+sum(h)-h[i])+v[i]+v[q]==5): return False
    return True
def domain(small):
    e=[(i,j,k) for i,h in enumerate(T) for j,v in enumerate(T)
       for k,w in enumerate(T) if band(h,v,w,small)]
    left=[0]*27; right=[0]*27
    for i,j,k in e:
        left[k]|=1<<(27*i+j)
        right[i]|=1<<(27*j+k)
    return {(i,j,k):[(left[i],right[k])] for i,j,k in e}
def size(B):
    return sum(a.bit_count()*b.bit_count() for rect in B.values() for a,b in rect)
def show(label,B):
    print(label,'uncertified',size(B),'middle keys',len(B),
          'seconds',round(time.monotonic()-start,1),flush=True)

arc=np.array([[set(a).isdisjoint(b) for b in P] for a in P])
reach=[np.eye(10,dtype=bool)]
for _ in range(3): reach.append(reach[-1]@arc)
def induced(p):
    return tuple(P.index(tuple(sorted((p[a],p[b])))) for a,b in P)
perms=[induced(p) for p in itertools.permutations(range(5))]
one=tuple(range(10))
g=induced((1,2,0,3,4))
gi=tuple(g.index(i) for i in range(10))
f=induced((0,2,1,3,4))
t=induced((0,1,2,4,3))
assert all(f[g[f[i]]]==gi[i] for i in range(10))
def make_machine(shifts,fix=None,cut=2):
    # At interface "cut" impose every listed twist; on the other two
    # interfaces impose identity. If fix is supplied that column's
    # receiving colors are invariant under fix.
    allow=[s for s in O if fix is None or s[(cut+1)%3]==fix[s[(cut+1)%3]]]
    group=[p for p in perms if all(p[q[i]]==q[p[i]] for q in shifts for i in range(10))
           and (fix is None or all(p[fix[i]]==fix[p[i]] for i in range(10)))]
    rep=lambda s:min(tuple(p[i] for i in s) for p in group)
    orbit=sorted((rep(s),s) for s in allow)
    reps=sorted(set(a for a,s in orbit))
    X=np.array(reps); Y=np.array([s for a,s in orbit])
    offsets=np.array([j for j,(a,s) in enumerate(orbit) if j==0 or orbit[j-1][0]!=a])
    D=len(X)
    di=np.ones((D,len(Y)),dtype=bool)
    hh=np.ones((3,4,D),dtype=bool)
    vv=np.ones((3,4,D,len(Y)),dtype=bool)
    for i in range(3):
        j=(i+1)%3
        for perm in (shifts if i==cut else (one,)):
            p=np.array(perm)
            di &= reach[3][X[:,i,None],p[Y[None,:,j]]]
            for L in (1,2,3): hh[i,L] &= reach[L][X[:,i],p[X[:,j]]]
        for L in (1,2,3): vv[i,L]=reach[L][X[:,i,None],Y[None,:,i]]
    row=[bits(hh[0,a]&hh[1,b]&hh[2,c]) for a,b,c in T]
    forward=[]; backward=[]
    for a,b,c in T:
        m=np.logical_or.reduceat(di&vv[0,a]&vv[1,b]&vv[2,c],offsets,axis=1)
        forward.append([bits(s) for s in m])
        backward.append([bits(s) for s in m.T])
    return row,forward,backward

def apply_machine(B,M):
    row,fw,bw=M
    def image(rel,m):
        out=0
        for z in bitindices(m): out|=rel[z]
        return out
    lf=[defaultdict(int) for _ in T]
    rt=[defaultdict(int) for _ in T]
    for v in range(27):
        for j in range(27):
            x=image(fw[v],row[j])
            y=image(bw[v],row[j])
            for i in range(27):
                lf[i][x&row[i]] |= 1<<(j*27+v)
                rt[i][y&row[i]] |= 1<<(v*27+j)
    @lru_cache(None)
    def advance(v,m): return image(fw[v],m)
    @lru_cache(None)
    def rejected(k,m):
        out=0
        for y,idx in rt[k].items():
            if not (y&m): out|=idx
        return out
    ans={}
    for (i,v,k),rect in B.items():
        rr=defaultdict(int)
        for mask,lgroup in lf[i].items():
            bm=rejected(k,advance(v,mask)&row[k])
            if not bm: continue
            for l,r in rect:
                if r&bm and l&lgroup: rr[r&bm] |= l&lgroup
        if rr: ans[i,v,k]=[(l,r) for r,l in rr.items()]
    return ans

class Joint:
    def __init__(self,lens):
        self.s=S=Solver(name='g4')
        self.groups=[[] for _ in range(21)]
        self.diags=[]
        self.nc=4+sum(4*(n-1) for n in lens)
        def var(i,a): return 1+10*i+a
        self.var=var
        self.gate=lambda j,L: 10*self.nc+3*j+L
        for u in range(self.nc):
            S.add_clause([var(u,a) for a in range(10)])
            for a,b in itertools.combinations(range(10),2): S.add_clause([-var(u,a),-var(u,b)])
        S.add_clause([var(0,0)])
        def add(u,v,j):
            (self.diags if j<0 else self.groups[j]).append((u,v))
            for L in ((3,) if j<0 else (1,2,3)):
                guard=[] if j<0 else [-self.gate(j,L)]
                for a in range(10):
                    bs=np.flatnonzero(reach[L][a]).tolist()
                    for x,y in ((u,v),(v,u)):
                        S.add_clause(guard+[-var(x,a)]+[var(y,b) for b in bs])
        pos=4
        for n in lens:
            def u(i,j): return (0 if i%n==0 else pos+4*(i%n-1))+j
            for i in range(n):
                for j in range(4): add(u(i,j),u(i+1,j),6*j+i%3)
                for j in range(3):
                    add(u(i,j),u(i,j+1),6*j+3+i%3)
                    add(u(i,j),u(i+1,j+1),-1)
            pos+=4*(n-1)
        self.groups=[np.array(e).T for e in self.groups]
    def run(self,h):
        vals=sum((T[x] for x in h),())
        S=self.s
        S.conf_budget(30000)
        ans=S.solve_limited(assumptions=[self.gate(j,L) for j,L in enumerate(vals)])
        if ans is not True: return ans,None
        m=set(S.get_model())
        c=np.array([next(a for a in range(10) if self.var(v,a) in m) for v in range(self.nc)])
        assert all(reach[3][c[u],c[v]] for u,v in self.diags)
        compat=np.zeros((21,4),dtype=bool)
        for j,(u,v) in enumerate(self.groups):
            for L in (1,2,3): compat[j,L]=reach[L][c[u],c[v]].all()
            assert compat[j,vals[j]]
        a=[np.array([all(compat[3*j+i,L] for i,L in enumerate(tpl)) for tpl in T]) for j in range(7)]
        return True,(bits(a[0][:,None]&a[1][None,:]),a[2],a[3],a[4],bits(a[5][:,None]&a[6][None,:]))
def sat_sweep(B,lens,limit):
    if not B: return
    o=Joint(lens); calls=0; failed=[]
    while B and time.monotonic()<limit:
        key=next(iter(B))
        l,r=B[key][0]
        x=(l&-l).bit_length()-1; y=(r&-r).bit_length()-1
        profile=(*divmod(x,27),*key,*divmod(y,27))
        ans,out=o.run(profile)
        calls+=1
        if ans is not True:
            failed.append((profile,str(ans)))
            lm,a,b,c,rm=1<<x,{key[0]:1},{key[1]:1},{key[2]:1},1<<y
            keys=[key]
        else:
            lm,a,b,c,rm=out
            keys=[k for k in B if a[k[0]] and b[k[1]] and c[k[2]]]
        for k in keys:
            rect=[]
            for l,r in B[k]:
                if not l&lm or not r&rm: rect.append((l,r)); continue
                if l&~lm: rect.append((l&~lm,r))
                if r&~rm: rect.append((l&lm,r&~rm))
            if rect: B[k]=rect
            else: del B[k]
    o.s.delete()
    print('joint circumferences',lens,'models',calls-len(failed),'unresolved examined',len(failed),
          'not examined/covered',size(B),'first unresolved',[(list(map(T.__getitem__,p)),z) for p,z in failed[:3]],
          'seconds',round(time.monotonic()-start,1),flush=True)

small=domain(True); big=domain(False)
show('n=3 eligible',small); show('r>=2 eligible',big)
m=make_machine((one,))
small=apply_machine(small,m); big=apply_machine(big,m)
show('n=3 after untwisted Petersen',small); show('r>=2 after untwisted Petersen',big)
sat_sweep(small,[3],min(stop,time.monotonic()+15))
# g and g^-1 close in both two and three blocks. A single g suffices if
# the receiving column is fixed by f, since conjugation by f supplies g^-1.
for shifts,fix,label in [((g,gi),None,'opposite 3-twists'),((g,),f,'reflected 3-twist'),
                         ((g,t),None,'order 3 or 2')]:
    for cut in (2,0,1):
        if not big or time.monotonic()>stop-25: break
        big=apply_machine(big,make_machine(shifts,fix,cut))
        show((label,cut),big)
if big:
    print('before joint SAT: example h0,v0,h1,v1,h2,v2,h3:',end=' ')
    key=next(iter(big)); l,r=big[key][0]
    p=(*divmod(next(bitindices(l)),27),*key,*divmod(next(bitindices(r)),27))
    print([T[x] for x in p],flush=True)
    sat_sweep(big,[6,9],stop)
```
