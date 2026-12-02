```python
import itertools, math, time, hashlib
from collections import Counter
from functools import lru_cache
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

start=time.monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
ix={z:k for k,z in enumerate(V)}
I=[z for z in V if min(*z,8-sum(z))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nb(z,k):
    a,b=D[k%6]; return z[0]+a,z[1]+b
E=[]; H=[]
for p in V:
    for k in range(3):
        q,r,t=(nb(p,j) for j in (k,k-1,k+1))
        if all(z in ix for z in (q,r,t)):
            E.append((p,q)); row=np.zeros(45,dtype=np.int64)
            for z,c in ((p,1),(q,1),(r,-1),(t,-1)): row[ix[z]]=c
            H.append(row)
H=np.array(H); A=H[:,[ix[z] for z in I]]
sides=[[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,8-i) for i in range(9)]]
gap=[[tuple(i for i,e in enumerate(E) if z in e) for z in side[1:-1]] for side in sides]
assert all(len(p)==2 for side in gap for p in side)
B=np.zeros((42,84),dtype=np.int64)
for j,p in enumerate(I):
    for k in range(6):
        q=nb(p,k)
        e=next(i for i,(u,v) in enumerate(E) if (u,v)==(p,q) or (u,v)==(q,p))
        B[2*j:2*j+2,e]=D[k]
assert not (B@H).any()
def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7 and np.max(abs(z),initial=0)<10**8:
            return z.astype(np.int64),q
    f=[Fraction(float(a)).limit_denominator(10000) for a in x]
    q=math.lcm(*(a.denominator for a in f))
    return np.array([int(a*q) for a in f],dtype=object),q

@lru_cache(None)
def lr1(a,b,c):
    if any(x>y for x,y in zip(a,c)) or sum(a)+sum(b)!=sum(c): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    f={}; used=[0]*len(b)
    def rec(pos):
        if pos==len(cells): return 1
        i,j=cells[pos]; ans=0
        for v in range(f.get((i-1,j),-1)+1,min(i,f.get((i,j+1),i))+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; f[i,j]=v
            ans+=rec(pos+1)
            used[v]-=1; del f[i,j]
            if ans>=2: return 2
        return ans
    return rec(0)
horn=[]; hk=Counter(); weights=Counter()
for r in range(1,8):
    ss=list(itertools.combinations(range(1,9),r))
    shapes=[tuple(reversed([x-i-1 for i,x in enumerate(v)])) for v in ss]
    by={}
    for i,sh in enumerate(shapes): by.setdefault(sum(sh),[]).append(i)
    for i,a in enumerate(shapes):
        for j,b in enumerate(shapes):
            for h in by.get(sum(a)+sum(b),()):
                if lr1(a,b,shapes[h])!=1: continue
                bb=np.zeros(45,dtype=np.int64)
                for side,sel in zip(sides,(ss[i],ss[j],tuple(9-z for z in ss[h]))):
                    for z in sel: bb[ix[side[z]]]+=1; bb[ix[side[z-1]]]-=1
                lp=linprog(np.ones(84),A_eq=H.T,b_eq=bb,bounds=(0,None),method='highs')
                assert lp.success
                v,q=rat(lp.x)
                assert min(v)>=0 and np.array_equal(H.T@v,q*bb)
                horn.append([int(x+1) for x in np.flatnonzero(v)])
                hk[r]+=1; weights[(q,int(max(v)))]+=1
print("exact positive-slack certificates for strict Horn inequalities",sorted(hk.items()),
      "denominator/max numerator",sorted(weights.items()),"seconds",round(time.monotonic()-start,1),flush=True)

# Select connected sets of interior hive vertices in the triangular grid.
# Only these moves are tested; a proof of UNSAT needs no completeness of
# this particular move bank. Test both their indicator and its negative.
adj=[sum(1<<j for j,q in enumerate(I) if q in [nb(p,k) for k in range(6)]) for p in I]
@lru_cache(None)
def mnb(m):
    if not m: return 0
    b=m&-m
    return adj[b.bit_length()-1]|mnb(m-b)
sets=[1<<j for j in range(21)]
masks=[]
for size in range(1,22):
    masks.extend(sets)
    nxt=set()
    for m in sets:
        x=mnb(m)&~m
        while x:
            b=x&-x; nxt.add(m|b); x-=b
    sets=list(nxt)
mnb.cache_clear()
masks=np.array(masks,dtype=np.uint32)
def pack(x):
    a=np.packbits(x,axis=1,bitorder="little")
    return np.pad(a,((0,0),(0,16-a.shape[1]))).copy().view('<u8').reshape(-1,2)
def bn(m):
    return int(m[0])|(int(m[1])<<64)
banks=[]; costs=[]
for sign in (1,-1):
    bank=[]; cost=[]
    for i in range(0,len(masks),4096):
        M=masks[i:i+4096,None]
        X=((M>>np.arange(21,dtype=np.uint32))&1).astype(np.int8)
        W=(-sign*X)@A.T.astype(np.int8)
        p=W>=1; q=W>=2
        bank.append(np.c_[pack(p),pack(q)])
        cost.append(np.sum(p,axis=1)+np.sum(q,axis=1))
    banks.append(np.vstack(bank)); costs.append(np.concatenate(cost))
print("connected signed moves",len(masks),"in each direction; seconds",
      round(time.monotonic()-start,1),flush=True)
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def var(i,h):
    return int(i+1+84*(h-1))
def demand(sign,j):
    w=banks[sign][j]; a,b=bn(w[:2]),bn(w[2:])
    return [-var(i,1) for i in bits(a&~b)]+[-var(i,2) for i in bits(b)]
sol=Solver(name="g4"); top=168
def fresh():
    global top
    top+=1; return top
def add(c): sol.add_clause(c)
for c in horn: add(c)
gv=[]
for side in gap:
    gs=[]
    for i,j in side:
        u=fresh(); gs.append(u)
        add([-u,var(i,1),var(j,1)]); add([u,-var(i,1)]); add([u,-var(j,1)])
    gv.append(gs)
for i in range(84): add([-var(i,2),var(i,1)])
def local(c):
    # All threshold-1/2 implications of this exact nonnegative relation.
    p=list(map(int,np.flatnonzero(c>0))); n=list(map(int,np.flatnonzero(c<0)))
    for hi in itertools.product(range(2),repeat=len(p)):
        rhs=sum(c[i]*h for i,h in zip(p,hi))
        for lo in itertools.product(range(3),repeat=len(n)):
            e=sum(-c[i]*l for i,l in zip(n,lo))-rhs
            if e>0 and not any(l and -c[i]<e for i,l in zip(n,lo)):
                add([var(i,h+1) for i,h in zip(p,hi)]+[-var(i,l) for i,l in zip(n,lo) if l])
for i in range(0,42,2):
    for c in (B[i],B[i+1],B[i]+B[i+1]):
        local(c); local(-c)
seen=[set(),set()]; state=None
def install(sign,j):
    global state
    j=int(j)
    if j in seen[sign]: return
    seen[sign].add(j); c=demand(sign,j)
    if sign==0: add(c); return
    m=fresh(); add(c+[m])
    if state is None: state=(m,None); return
    a,b=state; aa,bb=fresh(),fresh()
    add([-a,aa]); add([-m,aa]); add([-a,-m,bb])
    if b is not None: add([-b,bb]); add([-b,-m])
    state=aa,bb
for s in (0,1):
    for j in range(len(masks)):
        if int(masks[j]).bit_count()<=3: install(s,j)

def trial(t,maxmodels=80):
    ass=[(1 if m>>j&1 else -1)*u for m,side in zip(t,gv) for j,u in enumerate(side)]
    nsep=0
    for it in range(maxmodels+1):
        if time.monotonic()-start>257: return 'clock',it,nsep
        sol.conf_budget(18000)
        verdict=sol.solve_limited(assumptions=ass)
        if verdict is False: return 'UNSAT',it,nsep
        if verdict is None: return 'conflict budget',it,nsep
        if it==maxmodels: return 'model budget',it,nsep
        yes={z for z in sol.get_model() if 0<z<=168}
        lo=np.array([int(var(i,1) in yes)+int(var(i,2) in yes) for i in range(84)])
        banned=np.concatenate([pack((lo<h)[None,:])[0] for h in (1,2)])
        learned=False
        for s in (0,1):
            bank=banks[s]
            ok=np.flatnonzero(((bank[:,0]&banned[0])|(bank[:,1]&banned[1])|
                               (bank[:,2]&banned[2])|(bank[:,3]&banned[3]))==0)
            if len(ok)<=s*2: continue
            ranked=ok[np.argsort(costs[s][ok],kind='stable')]
            new=[int(j) for j in ranked if int(j) not in seen[s]]
            assert new
            for j in new[:28]: install(s,j)
            learned=True
        if learned: continue
        hi=np.where(lo<2,lo,-1)
        opt=linprog(np.r_[np.zeros(84),np.ones(84)],A_eq=np.c_[B,np.eye(42),-np.eye(42)],
                    b_eq=np.zeros(42),bounds=[(int(l),None if h<0 else int(h))
                    for l,h in zip(lo,hi)]+[(0,None)]*84,method='highs')
        assert opt.success
        if opt.fun<1e-7: return 'balanced box',it,nsep
        y,_=rat(opt.eqlin.marginals)
        for w in (B.T@y,-B.T@y):
            neg=np.flatnonzero(w<0); pos=np.flatnonzero(w>0)
            if np.any(hi[neg]<0): continue
            debt=-sum(int(w[i])*int(hi[i]) for i in neg)
            if sum(int(w[i])*int(lo[i]) for i in pos)<=debt: continue
            clause=[var(i,hi[i]+1) for i in neg]
            for i in sorted(pos,key=lambda j:-int(w[j])*int(lo[j])):
                if debt<0: break
                if lo[i]: clause.append(-var(i,lo[i])); debt-=int(w[i])*int(lo[i])
            assert debt<0
            add(clause); nsep+=1; break
        else: raise ArithmeticError("uncertified box separation")

rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def canon(t):
    u=tuple(rev[x] for x in t[::-1])
    return min(t,t[1:]+t[:1],t[2:]+t[:2],u,u[1:]+u[:1],u[2:]+u[:2])
def cost1(m):
    a=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(a,a[1:]))
cs=list(map(cost1,range(128))); by={}
for i,c in enumerate(cs): by.setdefault(c,[]).append(i)
def cohort(c):
    return [(a,b,d) for a in range(128) for b in range(a,128)
            for d in by.get(c-cs[a]-cs[b],()) if d>=a and (a,b,d)==canon((a,b,d))]
rng=np.random.default_rng(20261202)
for cv in (0,1,16,2,3,4,5,6,7,8,9,10,11,12,13,14,15):
    co=cohort(cv)
    samples=co if cv in (0,1,2,3) else [co[j] for j in rng.permutation(len(co))[:32]]
    hist=Counter(); digest=hashlib.sha256(); nmodel=nsep=0; misses=[]
    for t in samples:
        a,b,c=trial(t); hist[a]+=1; nmodel+=b; nsep+=c
        if a=='UNSAT': digest.update(bytes(t))
        elif len(misses)<3: misses.append((t,a,b))
        if a=='clock': break
    print("strict exact gap cost",cv,"tested",sum(hist.values()),"of",len(co),
          "outcomes",sorted(hist.items()),"models",nmodel,"certified balance cuts",nsep,
          "all installed +/- moves",list(map(len,seen)),"UNSAT mask digest",digest.hexdigest(),
          "unresolved",misses,"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>257: break
sol.delete()
```
