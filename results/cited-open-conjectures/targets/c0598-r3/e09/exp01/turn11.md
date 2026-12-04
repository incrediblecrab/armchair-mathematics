```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def add(H,x):
    return tuple(m|(((x>>i)&1)<<len(H)) for i,m in enumerate(H))+(x,)

@lru_cache(None)
def pairs(n): return tuple(combinations(range(n),2))

bad5={}; bad4=({}, {})
for p in permutations(range(6)):
    E={tuple(sorted(q)) for q in zip(p,p[1:])}
    for k in (4,5):
        f=sum(1<<j for j,e in enumerate(pairs(k)) if e in E)
        x=sum(1<<i for i in range(k) if (i,k) in E)
        if k==5: bad5[f]=bad5.get(f,0)|1<<x
        else:
            y=sum(1<<i for i in range(k) if (i,5) in E)
            bad4[int((4,5) in E)].setdefault(f,[0]*16)[x]|=1<<y

@lru_cache(maxsize=6000)
def project(h,I):
    return bytes(sum(((x>>i)&1)<<j for j,i in enumerate(I)) for x in range(1<<h))

def sub(H,I):
    return sum(1<<j for j,(a,b) in enumerate(pairs(len(I))) if H[I[a]]>>I[b]&1)

@lru_cache(None)
def triples(h):
    T=tuple(combinations_with_replacement(range(h),3))
    return T,{t:i for i,t in enumerate(T)}

class Arena:
    def __init__(self,H,base,n=None,d=None,cost=1,parent=None,x=None,dom=True):
        self.H=H; self.h=h=len(H); self.base=base; self.n=n; self.d=d; self.cost=cost; self.dom=dom
        mask=(1<<base)-1
        cap=[d-m.bit_count() if d is not None else 10**5 for m in H]
        left=n-h if n is not None else 10**5
        slack=sum(cap[:base])-cost*left if n is not None else 10**8
        tight=sum(1<<i for i,c in enumerate(cap) if c<=0)
        if parent is None:
            allowed=(1<<(1<<h))-1
            for I in combinations(range(h),5):
                f=bad5.get(sub(H,I))
                if f:
                    pr=project(h,I)
                    allowed&=~sum(1<<i for i,v in enumerate(pr) if f>>v&1)
            raw=bits(allowed)
        else:
            j=parent.ix[x]
            raw=(parent.rr[i]|(e<<(h-1)) for e in (0,1) for i in bits(parent.pos[e][j]))
        self.rr=rr=sorted(y for y in raw if left>0 and (not dom or y&mask) and
                          not y&tight and (d is None or y.bit_count()<=d) and
                          (y&mask).bit_count()-cost<=slack)
        self.ix={y:j for j,y in enumerate(rr)}
        u=len(rr); full=(1<<u)-1
        if parent is None: pos=([full]*u,[full]*u)
        else:
            ids=[parent.ix[y&((1<<(h-1))-1)] for y in rr]
            groups=[0]*len(parent.rr)
            for i,j in enumerate(ids): groups[j]|=1<<i
            # Lift a mask in the parent alphabet only once per distinct set.
            cache={}
            def lift(z):
                if z not in cache:
                    w=0
                    for i in bits(z): w|=groups[i]
                    cache[z]=w
                return cache[z]
            pos=tuple([lift(old[i]) for i in ids] for old in parent.pos)
        if left<2:
            pos=([0]*u,[0]*u)
        else:
            Is=(combinations(range(h),4) if parent is None else
                (I+(h-1,) for I in combinations(range(h-1),3)))
            for I in Is:
                f=sub(H,I)
                if f not in bad4[0] and f not in bad4[1]: continue
                pr=project(h,I); lab=[pr[y] for y in rr]
                g=[0]*16
                for j,v in enumerate(lab): g[v]|=1<<j
                for e in (0,1):
                    if f in bad4[e]:
                        inv=[~sum(g[j] for j in bits(z)) for z in bad4[e][f]]
                        pos[e][:]=[z&inv[v] for z,v in zip(pos[e],lab)]
            if d is not None:
                near=sum(1<<i for i,v in enumerate(cap) if v==1)
                cols=[sum(1<<j for j,y in enumerate(rr) if y>>i&1) for i in range(h)]
                excess=[(y&mask).bit_count()-cost for y in rr]
                ex={a:sum(1<<j for j,b in enumerate(excess) if a+b>slack) for a in set(excess)}
                sat=sum(1<<j for j,y in enumerate(rr) if y.bit_count()>=d)
                for i,y in enumerate(rr):
                    inv=ex[excess[i]]
                    for j in bits(y&near): inv|=cols[j]
                    pos[0][i]&=~inv
                    pos[1][i]&=~(sat|inv)
                    if y.bit_count()>=d: pos[1][i]=0
        self.pos=pos
        cols=[sum(1<<(h+j) for j,y in enumerate(rr) if y>>i&1) for i in range(h)]
        self.N=[m|1<<i|cols[i] for i,m in enumerate(H)]+[
            y|1<<(h+j)|(pos[1][j]<<h) for j,y in enumerate(rr)]
        self.T,self.it=triples(h)
        nb=[tuple(bits(m|1<<i)) for i,m in enumerate(H)]
        self.M=[tuple(sorted({self.it[tuple(sorted(t))] for t in product(*(nb[i] for i in c))}))
                for c in self.T]
        f=(1<<(h+u))-1
        self.S=[f&~(self.N[a]|self.N[b]|self.N[c]) for a,b,c in self.T]
        if min(cap)<0 or slack<0 or (n is not None and h<n and not rr): self.S=[0]*len(self.T)

    def close(self):
        while all(self.S):
            im={}
            for s in set(self.S):
                z=0
                for j in bits(s): z|=self.N[j]
                im[s]=z
            U=[im[s] for s in self.S]; new=[]
            for s,ds in zip(self.S,self.M):
                for i in ds:
                    s&=U[i]
                    if not s: break
                new.append(s)
            if new==self.S: return
            self.S=new
        self.S=[0]*len(self.S)

    def child(self,x):
        return Arena(add(self.H,x),self.base,self.n,self.d,self.cost,self,x,self.dom)

def mapping(a,b):
    h=a.h
    labels=list(range(h))+[h+a.ix[b.H[-1]]]+[h+a.ix[x&((1<<h)-1)] for x in b.rr]
    g=[0]*len(a.N)
    for i,j in enumerate(labels): g[j]|=1<<i
    return tuple(b.it[t] for t in a.T),g

def pull(a,b,ix,g):
    cache={}
    for i,s in enumerate(a.S):
        if s not in cache:
            z=0
            for j in bits(s): z|=g[j]
            cache[s]=z
        b.S[ix[i]]&=cache[s]

def stats(a):
    return sum(x.bit_count() for x in a.S),min(x.bit_count() for x in a.S)

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
D6=tuple(tuple((i*s+b)%6 for i in range(6)) for s in (-1,1) for b in range(6))
def perm(x,g): return sum(1<<g[i] for i in bits(x))
def std(x):
    return min((perm(x,g),g) for g in D6)

# Compute a reusable 7-mark rule for every symmetry class of a first
# mark. For each possible robber outside those seven, mark the actual
# robber too: its cop-to-move state must survive the 8-mark game. A
# second closure on the seven marks uses all these individual exclusions.
def rulebook(root):
    root.close(); t0=monotonic(); books={}; details=[]
    for x in sorted({std(x)[0] for x in root.rr}):
        a=root.child(x); ix,g=mapping(root,a); pull(root,a,ix,g); a.close()
        before=stats(a); count=0
        for y in a.rr:
            b=a.child(y)
            ib,gb=mapping(a,b); pull(a,b,ib,gb); b.close()
            bit=1<<(a.h+a.ix[y])
            for i,j in enumerate(ib):
                if not b.S[j]>>a.h&1: a.S[i]&=~bit
            count+=1
        a.close()
        books[x]=a
        details.append((x,count,before,stats(a)))
    print("unbounded C6 rulebook (first trace, second-trace cases, states before/after)",
          details,"seconds",round(monotonic()-t0,2),flush=True)
    return books

def import_rules(a,books):
    h=a.h
    for v in range(6,h):
        x,g=std(a.H[v]&63); b=books[x]
        def tolocal(i): return g[i] if i<6 else 6
        marks=tuple(range(6))+(v,)
        labels=[]
        for i in range(h):
            if i in marks: labels.append(tolocal(i)); continue
            y=perm(a.H[i]&63,g)|(((a.H[i]>>v)&1)<<6)
            labels.append(7+b.ix[y])
        for z in a.rr:
            y=perm(z&63,g)|(((z>>v)&1)<<6)
            labels.append(7+b.ix[y])
        groups=[0]*len(b.N)
        for i,j in enumerate(labels): groups[j]|=1<<i
        cache={}
        for c in combinations_with_replacement(marks,3):
            s=b.S[b.it[tuple(sorted(map(tolocal,c)))]]
            if s not in cache:
                z=0
                for j in bits(s): z|=groups[j]
                cache[s]=z
            a.S[a.it[c]]&=cache[s]

def witnesses(a,req):
    if not all(a.S): return 'initial triple',()
    if any(not a.S[a.it[c]]>>r&1 for c,r in req): return 'required state',()
    K=(1<<a.h)-1; choices=[]
    def test(z,c,tag):
        if not z&K: choices.append((z.bit_count(),tag,c,z))
    for c,r in req:
        for j in a.M[a.it[c]]: test(a.S[j]&a.N[r],a.T[j],0)
    for c,s in zip(a.T,a.S): test(s,c,1)
    if not choices: return 'open kernel',()
    _,_,c,z=min(choices)
    return c,tuple(a.rr[j-a.h] for j in bits(z))

start=monotonic()
root=Arena(C,6,cost=2)
books=rulebook(root)
# A single new mark can be transported through any dihedral relabeling.
for y in root.rr:
    x,g=std(y); b=books[x]
    j=6+root.ix[y]
    for i,c in enumerate(root.T):
        t=tuple(sorted(g[z] for z in c))
        if not b.S[b.it[t]]>>6&1: root.S[i]&=~(1<<j)
root.close()
print("root after 2-mark rules",stats(root),
      "even parity safe traces",[root.rr[j-6] for j in bits(root.S[root.it[0,2,4]]) if j>=6],
      flush=True)

def csearch(n,d,budget,depthlim):
    t0=monotonic(); deadline=t0+budget; ledger=Counter(); depths=Counter(); first=[]; digest=sha256()
    a=Arena(C,6,n,d,2)
    a=a.child(42).child(21|64)
    def dfs(a,req,seq):
        if monotonic()>deadline: ledger['budget']+=1; return
        import_rules(a,books); a.close()
        why,choices=witnesses(a,req)
        depths[a.h]+=1; digest.update(repr((seq,why,choices)).encode())
        if isinstance(why,str):
            ledger[why]+=1
            if why=='open kernel' and not first: first.append((seq,req))
            return
        if a.h>=depthlim:
            ledger['depth']+=1
            if not first: first.append((seq,why,choices))
            return
        ledger['branches']+=1
        for m in choices:
            if monotonic()>deadline: ledger['budget']+=1; continue
            b=a.child(m)
            ix,g=mapping(a,b); pull(a,b,ix,g)
            dfs(b,req+((why,a.h),),seq+(m,))
    dfs(a,(((0,2,4),6),((1,3,5),7)),())
    print("C6 no minimum-order filters",n,d,"depths",sorted(depths.items()),"ledger",dict(ledger),
          "first open",first,"digest",digest.hexdigest(),"sec",round(monotonic()-t0,2),flush=True)
    return not any(ledger[k] for k in ('budget','depth','open kernel'))

# Keep exponential trace projection tables strictly bounded in size.
# At large mark counts project only the traces actually used.
oldproject=project
@lru_cache(maxsize=3000)
def project(h,I):
    if h<=10: return oldproject(h,I)
    class Projection:
        def __getitem__(self,x):
            return sum(((x>>v)&1)<<j for j,v in enumerate(I))
    return Projection()

if all(root.S):
    for n,d,budget,depth in ((23,12,24,18),(24,13,35,19),(None,None,65,21)):
        csearch(n,d,budget,depth)

# Independent biclique work: all within-side patterns are allowed. A
# minimal two-sided anchor needs a private outside neighbor for EVERY
# member of a nonsingleton side. Thus no side opposite such a member
# can saturate its degree cap, even if it is internally independent.
import networkx as nx
atlas={}
for g in nx.graph_atlas_g():
    if len(g):
        atlas.setdefault(len(g),[]).append(tuple(sum(1<<j for j in g[i]) for i in range(len(g))))
def join(A,B):
    a,b=len(A),len(B)
    return tuple(m|(((1<<b)-1)<<a) for m in A)+tuple((m<<a)|((1<<a)-1) for m in B)
for n in (22,23,24):
    out=Counter()
    for a0 in range(2,7):
        for b0 in range(a0,7):
            if 7*(a0+b0)-2*a0*b0<n or 2*(a0+b0)>n: continue
            for i,A in enumerate(atlas[a0]):
                for j,B in enumerate(atlas[b0]):
                    if a0==b0 and i>j: continue
                    H=join(A,B); cap=[6-z.bit_count() for z in H]
                    if min(cap)>=1 and sum(cap)>=n-len(H): out[a0,b0]+=1
    print("minimal nonstar side-pattern counts, degree cap 6, order",n,sorted(out.items()),flush=True)
print("elapsed",round(monotonic()-start,1),flush=True)
```
