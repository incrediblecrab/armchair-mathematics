```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic
import numpy as np

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def add(H,x):
    return tuple(m|(((x>>i)&1)<<len(H)) for i,m in enumerate(H))+(x,)

def pm(x,g): return sum(1<<g[i] for i in bits(x))

def induced(H,I):
    return tuple(sum(((H[v]>>w)&1)<<j for j,w in enumerate(I)) for v in I)

@lru_cache(None)
def pairs(n): return tuple(combinations(range(n),2))

def sub(H,I):
    return sum(1<<j for j,(a,b) in enumerate(pairs(len(I))) if H[I[a]]>>I[b]&1)

# Independent local pattern generation: exactly the 360 labeled P6 edge
# sets, with the old vertices in positions 0..4 or 0..3, respectively.
bad5={}; bad4=({}, {})
paths={frozenset(tuple(sorted(q)) for q in zip(p,p[1:])) for p in permutations(range(6))}
assert len(paths)==360
for E in paths:
    for k in (4,5):
        f=sum(1<<j for j,e in enumerate(pairs(k)) if e in E)
        x=sum(1<<i for i in range(k) if (i,k) in E)
        if k==5: bad5[f]=bad5.get(f,0)|1<<x
        else:
            y=sum(1<<i for i in range(k) if (i,5) in E)
            bad4[int((4,5) in E)].setdefault(f,[0]*16)[x]|=1<<y

def pr(nums,I):
    z=(nums>>I[0])&1
    for j,i in enumerate(I[1:],1): z|=((nums>>i)&1)<<j
    return z

def pack(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")

def tabs(N):
    out=[]
    for base in range(0,len(N),4):
        t=[0]*16
        for z in range(1,16):
            j=base+(z&-z).bit_length()-1
            t[z]=t[z&(z-1)]|(N[j] if j<len(N) else 0)
        out.append(t)
    return out

def image(s,tb):
    w=0
    for i,b in enumerate(s.to_bytes((s.bit_length()+7)//8,"little")):
        w|=tb[2*i][b&15]
        if b&240: w|=tb[2*i+1][b>>4]
    return w

@lru_cache(maxsize=32)
def game_moves(H):
    T=tuple(combinations_with_replacement(range(len(H)),3))
    ix={c:i for i,c in enumerate(T)}
    near=[tuple(bits(m|1<<i)) for i,m in enumerate(H)]
    M=[tuple(sorted({ix[tuple(sorted(q))] for q in product(*(near[v] for v in c))})) for c in T]
    return T,ix,M

class Scope:
    def __init__(self,H,n,d,cost):
        self.base=len(H); self.n=n; self.d=d; self.cost=cost
        self.aut=[g for g in permutations(range(len(H))) if induced(H,g)==H]
        self.books={}; self.pairs={}; self.ledger=Counter()
        self.root=Arena(self,H)
        self.trans={x:min((pm(x,g),tuple(g.index(i) for i in range(len(H)))) for g in self.aut)
                    for x in self.root.rr}

class Arena:
    def __init__(self,scope,H,parent=None,x=None):
        self.sc=scope; self.H=H; self.h=h=len(H)
        base=scope.base; mask=(1<<base)-1
        left=scope.n-h if scope.n is not None else None
        cap=[scope.d-m.bit_count() for m in H] if scope.d is not None else None
        slack=sum(cap[:base])-scope.cost*left if cap is not None and left is not None else None
        if parent is None:
            nums=np.arange(1,1<<h,dtype=np.int64); keep=(nums&mask)!=0
            for I in combinations(range(h),5):
                f=bad5.get(sub(H,I))
                if f: keep&=~np.array([bool(f>>j&1) for j in range(32)])[pr(nums,I)]
            raw=nums[keep].tolist()
        else:
            j=parent.ix[x]
            raw=[parent.rr[i]|(e<<(h-1)) for e in (0,1) for i in bits(parent.pos[e][j])]
        tight=sum(1<<i for i,c in enumerate(cap) if c<=0) if cap is not None else 0
        self.rr=rr=sorted(y for y in raw if (left is None or left>0) and not y&tight and
                          (cap is None or y.bit_count()<=scope.d) and
                          (slack is None or (y&mask).bit_count()-scope.cost<=slack))
        self.ix={y:i for i,y in enumerate(rr)}
        u=len(rr); full=(1<<u)-1
        if parent is None: pos=([full]*u,[full]*u)
        else:
            ids=[parent.ix[y&((1<<(h-1))-1)] for y in rr]
            groups=[0]*len(parent.rr)
            for i,j in enumerate(ids): groups[j]|=1<<i
            tb=tabs(groups); cache={}
            def lift(z):
                if z not in cache: cache[z]=image(z,tb)
                return cache[z]
            pos=tuple([lift(o[i]) for i in ids] for o in parent.pos)
        cols=[sum(1<<j for j,y in enumerate(rr) if y>>i&1) for i in range(h)]
        if left is not None and left<2: pos=([0]*u,[0]*u)
        elif u:
            nums=np.array(rr,dtype=np.int64)
            Is=(combinations(range(h),4) if parent is None else
                (I+(h-1,) for I in combinations(range(h-1),3)))
            for I in Is:
                f=sub(H,I)
                if f not in bad4[0] and f not in bad4[1]: continue
                z=pr(nums,I); grp=[pack(z==i) for i in range(16)]; lab=z.tolist()
                for e in (0,1):
                    if f in bad4[e]:
                        inv=[~sum(grp[j] for j in bits(y)) for y in bad4[e][f]]
                        pos[e][:]=[w&inv[b] for w,b in zip(pos[e],lab)]
            if cap is not None:
                near=sum(1<<i for i,c in enumerate(cap) if c==1)
                ex=[(y&mask).bit_count()-scope.cost for y in rr]
                eb={a:sum(1<<j for j,b in enumerate(ex) if slack is not None and a+b>slack) for a in set(ex)}
                sat=sum(1<<j for j,y in enumerate(rr) if y.bit_count()==scope.d)
                for i,y in enumerate(rr):
                    inv=eb[ex[i]]
                    for j in bits(y&near): inv|=cols[j]
                    pos[0][i]&=~inv; pos[1][i]&=~(sat|inv)
                    if sat>>i&1: pos[1][i]=0
        self.pos=pos
        self.N=[m|1<<i|(cols[i]<<h) for i,m in enumerate(H)]+[
            y|1<<(h+i)|(pos[1][i]<<h) for i,y in enumerate(rr)]
        self.tabs=tabs(self.N)
        self.T,self.it,self.M=game_moves(H)
        f=(1<<(h+u))-1
        self.S=[f&~(self.N[a]|self.N[b]|self.N[c]) for a,b,c in self.T]
        if ((left is not None and (left<0 or left>0 and not rr)) or
            (slack is not None and slack<0) or (cap is not None and min(cap)<0)):
            self.S=[0]*len(self.T)

    def close(self):
        while all(self.S):
            im={s:image(s,self.tabs) for s in set(self.S)}
            U=[im[s] for s in self.S]; new=[]
            for s,ds in zip(self.S,self.M):
                for j in ds:
                    s&=U[j]
                    if not s: break
                new.append(s)
            if new==self.S: return
            self.S=new
        self.S=[0]*len(self.S)

    def child(self,x): return Arena(self.sc,add(self.H,x),self,x)

def transfer(b,a,marks):
    assert induced(b.H,marks)==a.H
    loc={v:i for i,v in enumerate(marks)}; h=a.h
    def comp(z): return sum(((z>>v)&1)<<i for i,v in enumerate(marks))
    labels=[loc[i] if i in loc else h+a.ix[comp(z)] for i,z in enumerate(b.H)]
    labels.extend(h+a.ix[comp(z)] for z in b.rr)
    g=[0]*len(a.N)
    for i,j in enumerate(labels): g[j]|=1<<i
    tb=tabs(g); cache={}; ix=[]
    for c,s in zip(a.T,a.S):
        j=b.it[tuple(sorted(marks[v] for v in c))]; ix.append(j)
        if s not in cache: cache[s]=image(s,tb)
        b.S[j]&=cache[s]
    return ix

def onebooks(sc):
    root=sc.root; root.close(); h=root.h; details=[]
    for x in sorted({v[0] for v in sc.trans.values()}):
        a=root.child(x); transfer(a,root,tuple(range(h))); a.close()
        for y in a.rr:
            b=a.child(y); ix=transfer(b,a,tuple(range(h+1))); b.close()
            bit=1<<(h+1+a.ix[y])
            for i,j in enumerate(ix):
                if not b.S[j]>>(h+1)&1: a.S[i]&=~bit
        a.close(); sc.books[x]=a
        details.append((x,len(a.rr),sum(s.bit_count() for s in a.S)))
    for y,(x,marks) in sc.trans.items():
        a=sc.books[x]; bit=1<<(h+root.ix[y])
        for i,c in enumerate(a.T):
            if max(c)>=h: continue
            j=root.it[tuple(sorted(marks[v] for v in c))]
            if not a.S[i]>>h&1: root.S[j]&=~bit
    root.close()
    return details

def import1(sc,a,v):
    x,marks=sc.trans[a.H[v]&((1<<sc.base)-1)]
    transfer(a,sc.books[x],marks+(v,))

def import2(sc,a,v,w):
    h=sc.base; mask=(1<<h)-1
    x,y,marks=min((pm(a.H[i]&mask,g),pm(a.H[j]&mask,g)|(((a.H[j]>>i)&1)<<h),
                   tuple(g.index(z) for z in range(h))+(i,j))
                  for i,j in ((v,w),(w,v)) for g in sc.aut)
    if (x,y) not in sc.pairs:
        b=sc.books[x].child(y)
        import1(sc,b,h); import1(sc,b,h+1); b.close()
        if x.bit_count()==1 and (y&mask).bit_count()==1:
            for z in b.rr:
                if (z&mask).bit_count()!=1: continue
                c=b.child(z); ix=transfer(c,b,tuple(range(h+2)))
                for i in (h,h+1,h+2): import1(sc,c,i)
                c.close()
                bit=1<<(h+2+b.ix[z])
                for i,j in enumerate(ix):
                    if not c.S[j]>>(h+2)&1: b.S[i]&=~bit
                sc.ledger["third marks"]+=1
            b.close()
        sc.pairs[x,y]=b
    transfer(a,sc.pairs[x,y],marks)

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
def run(H,n,d,seconds,cycle=False):
    start=monotonic(); deadline=start+seconds
    sc=Scope(H,n,d,2 if cycle else 1); a=sc.root
    details=onebooks(sc)
    tree=[]; L=Counter(); digest=sha256(); openex=[]
    if cycle:
        for c,mask in (((0,2,4),42),((1,3,5),21)):
            assert a.S[a.it[c]]==1<<(6+a.ix[mask])
        assert a.it[1,3,5] in a.M[a.it[0,2,4]]
        a=a.child(42).child(21|64)
        req=(((0,2,4),6),((1,3,5),7))
        for v in (6,7): import1(sc,a,v)
    else:
        req=()
    def dfs(a,req,seq):
        if monotonic()>deadline: L["budget frontier"]+=1; return
        a.close(); h=a.h; K=(1<<h)-1
        if not all(a.S): entry=("empty triple",)
        elif any(not a.S[a.it[c]]>>r&1 for c,r in req):
            entry=("required state lost",next((c,r) for c,r in req if not a.S[a.it[c]]>>r&1))
        else:
            choices=[]
            def consider(w,c,tag):
                if not w&K: choices.append((w.bit_count(),tag,c,w))
            for c,r in req:
                for j in a.M[a.it[c]]: consider(a.S[j]&a.N[r],a.T[j],0)
            for c,s in zip(a.T,a.S): consider(s,c,1)
            if not choices: entry=("open kernel",)
            else:
                count,tag,c,q=min(choices)
                labels=tuple(a.rr[j-h] for j in bits(q))
                entry=("split" if h<19 and len(a.rr)<6500 else "size frontier",c,tag,labels)
        L[entry[0]]+=1; digest.update(repr((seq,entry)).encode())
        if cycle: tree.append((seq,entry))
        if entry[0] in ("open kernel","size frontier") and not openex: openex.append((seq,entry))
        if entry[0]=="split":
            _,c,tag,labels=entry
            for x in labels:
                if monotonic()>deadline: L["budget frontier"]+=1; continue
                b=a.child(x); transfer(b,a,tuple(range(h)))
                import1(sc,b,h)
                if not cycle:
                    for w in range(sc.base,h): import2(sc,b,w,h)
                dfs(b,req+((c,h),),seq+(x,))
    dfs(a,req,())
    print("anchor, order, degree",H,n,d,"closure ledger",dict(L),"open example",openex,
          "branch digest",digest.hexdigest(),"seconds",round(monotonic()-start,1),flush=True)
    if cycle:
        print("C6 one-mark rules (canonical mask, tested second traces, surviving states)",details,
              "root safe states",sum(s.bit_count() for s in sc.root.S),
              "FULL exclusion tree (added masks after 42,85; tag 0=reply, 1=initial)",tree,flush=True)
    return not any(L[k] for k in ("open kernel","size frontier","budget frontier"))

# First replay and print the ENTIRE order-independent C6 tree, not just
# a checksum. The following biclique computations do not use that result.
run(C,None,None,30,True)
diamond=(14,13,3,3); clique=(14,13,11,7); square=(12,12,3,3)
start=monotonic()
for H in (diamond,clique,square):
    run(H,24,9,24)
for H in (diamond,square,clique):
    rem=245-(monotonic()-start)
    if rem<3: break
    run(H,None,None,min(55,rem))
```
