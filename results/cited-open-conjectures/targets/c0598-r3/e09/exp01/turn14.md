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

def induced(H,I):
    return tuple(sum(((H[i]>>v)&1)<<j for j,v in enumerate(I)) for i in I)

def has_path6(H):
    def go(v,rest,l):
        if l==6: return True
        return any(go(w,rest&~H[v]&~(1<<v),l+1) for w in bits(H[v]&rest))
    f=(1<<len(H))-1
    return any(go(i,f^(1<<i),1) for i in range(len(H)))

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

def sub(H,I):
    return sum(1<<j for j,(a,b) in enumerate(pairs(len(I))) if H[I[a]]>>I[b]&1)

def project(z,I):
    v=(z>>I[0])&1
    for j,i in enumerate(I[1:],1): v|=((z>>i)&1)<<j
    return v

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')

def tables(N):
    out=[]
    for base in range(0,len(N),4):
        t=[0]*16
        for z in range(1,16):
            b=z&-z; i=base+b.bit_length()-1
            t[z]=t[z^b]|(N[i] if i<len(N) else 0)
        out.append(t)
    return out

def image(z,t):
    w=0
    for i,b in enumerate(z.to_bytes((z.bit_length()+7)//8,'little')):
        w|=t[2*i][b&15]
        if b&240: w|=t[2*i+1][b>>4]
    return w

@lru_cache(None)
def indices(h):
    ts=tuple(combinations_with_replacement(range(h),3))
    return ts,{c:i for i,c in enumerate(ts)}

class Arena:
    def __init__(self,H,parent=None,x=None):
        h=self.h=len(H); self.H=H
        if parent is None:
            nums=np.arange(1,1<<h,dtype=np.int64); keep=(nums&15)!=0
            for I in combinations(range(h),5):
                f=bad5.get(sub(H,I))
                if f: keep&=~np.array([bool(f>>j&1) for j in range(32)])[project(nums,I)]
            rr=nums[keep].tolist()
        else:
            j=parent.ix[x]
            rr=sorted(parent.rr[i]|(e<<(h-1)) for e in (0,1) for i in bits(parent.pos[e][j]))
        self.rr=rr; self.ix={x:i for i,x in enumerate(rr)}
        u=len(rr); full=(1<<u)-1
        if parent is None: pos=([full]*u,[full]*u)
        else:
            ids=[parent.ix[y&((1<<(h-1))-1)] for y in rr]
            groups=[0]*len(parent.rr)
            for i,j in enumerate(ids): groups[j]|=1<<i
            tb=tables(groups); cache={}
            def lift(z):
                if z not in cache: cache[z]=image(z,tb)
                return cache[z]
            pos=tuple([lift(o[i]) for i in ids] for o in parent.pos)
        nums=np.array(rr,dtype=np.int64)
        Is=(combinations(range(h),4) if parent is None else
            (I+(h-1,) for I in combinations(range(h-1),3)))
        for I in Is:
            f=sub(H,I)
            if f not in bad4[0] and f not in bad4[1]: continue
            z=project(nums,I); g=[pack(z==i) for i in range(16)]; lab=z.tolist()
            for e in (0,1):
                if f in bad4[e]:
                    inv=[~sum(g[j] for j in bits(y)) for y in bad4[e][f]]
                    pos[e][:]=[w&inv[b] for w,b in zip(pos[e],lab)]
        self.pos=pos
        cols=[sum(1<<j for j,y in enumerate(rr,h) if y>>i&1) for i in range(h)]
        self.N=[m|1<<i|cols[i] for i,m in enumerate(H)]+[
            y|1<<(h+j)|(pos[1][j]<<h) for j,y in enumerate(rr)]
        self.tabs=tables(self.N)
        self.T,self.it=indices(h)
        self.near=[tuple(bits(m|1<<i)) for i,m in enumerate(H)]
        self.dest={}
        f=(1<<(h+u))-1
        self.S=[f&~(self.N[a]|self.N[b]|self.N[c]) for a,b,c in self.T]

    def child(self,x): return Arena(add(self.H,x),self,x)

    def moves(self,c):
        if c not in self.dest:
            self.dest[c]=tuple(sorted({self.it[tuple(sorted(q))] for q in product(*(self.near[i] for i in c))}))
        return self.dest[c]

    def close(self):
        while all(self.S):
            im={s:image(s,self.tabs) for s in set(self.S)}
            vals=[im[s] for s in self.S]
            # Three independent cop moves, factored into three universal
            # quantifiers. Only coordinates not yet quantified are symmetric.
            h=self.h; V=range(h)
            p={}
            for a in V:
                for b,c in combinations_with_replacement(V,2):
                    w=vals[self.it[tuple(sorted((self.near[a][0],b,c)))]]
                    for i in self.near[a][1:]:
                        w&=vals[self.it[tuple(sorted((i,b,c)))]]
                        if not w: break
                    p[a,b,c]=w
            q={}
            for a,b in combinations_with_replacement(V,2):
                for c in V:
                    w=-1
                    for i in self.near[b]:
                        w&=p[a,min(i,c),max(i,c)]
                        if not w: break
                    q[a,b,c]=w
            new=[]
            for (a,b,c),s in zip(self.T,self.S):
                for i in self.near[c]:
                    s&=q[a,b,i]
                    if not s: break
                new.append(s)
            if new==self.S: return
            self.S=new
        self.S=[0]*len(self.S)

def transfer(b,a,marks):
    h=a.h; loc={v:i for i,v in enumerate(marks)}
    def comp(z): return sum(((z>>v)&1)<<i for i,v in enumerate(marks))
    labels=[loc[i] if i in loc else h+a.ix[comp(z)] for i,z in enumerate(b.H)]
    labels.extend(h+a.ix[comp(z)] for z in b.rr)
    g=[0]*len(a.N)
    for i,j in enumerate(labels): g[j]|=1<<i
    tabs=tables(g); cache={}; ix=[]
    for c,s in zip(a.T,a.S):
        j=b.it[tuple(sorted(marks[v] for v in c))]; ix.append(j)
        if s not in cache: cache[s]=image(s,tabs)
        b.S[j]&=cache[s]
    return ix

def pm(z,g): return sum(1<<g[i] for i in bits(z))

def vacancy(i): return tuple(v for v in range(4) if v!=i)

# Every vacancy triple can switch to every other in ONE simultaneous turn
# (slide along an anchor path). Therefore a robber at singleton 0 must
# have three distinct adjacent singleton replies 1,2,3 in the winning
# relation. Choose all four actual witnesses, not arbitrary copies.
def seeds(H,pivot):
    G=H
    for i in range(4): G=add(G,1<<i)
    pp=list(combinations([i for i in range(4) if i!=pivot],2))
    ans=[]
    for m in range(8):
        A=list(G)
        for i,j in [(pivot,i) for i in range(4) if i!=pivot]+[pp[j] for j in bits(m)]:
            A[4+i]|=1<<(4+j); A[4+j]|=1<<(4+i)
        if not has_path6(A): ans.append((m,tuple(A)))
    return ans

def experiment(H,budget):
    start=monotonic(); deadline=start+budget
    root=Arena(H); root.close()
    assert all(root.it[vacancy(j)] in root.moves(vacancy(i)) for i in range(4) for j in range(4))
    aut=[g for g in permutations(range(4)) if induced(H,g)==H]
    # Build rules for one and two particular exterior vertices. In the
    # latter case refine with a third mark when all first three marks are
    # singleton types. Transport only through verified anchor automorphisms.
    book={}; cache2={}; ledger=Counter()
    def one_key(x):
        return min((pm(x,g),g) for g in aut)
    def two_key(HH,v,w):
        return min((pm(HH[vv]&15,g),pm(HH[ww]&15,g)|(((HH[vv]>>ww)&1)<<4),
                    tuple(g.index(i) for i in range(4))+(vv,ww))
                   for vv,ww in ((v,w),(w,v)) for g in aut)
    for x in sorted({one_key(x)[0] for x in root.rr}):
        b=root.child(x); transfer(b,root,(0,1,2,3)); b.close()
        for y in b.rr:
            c=b.child(y)
            iy=transfer(c,b,tuple(range(5))); c.close()
            bit=1<<(5+b.ix[y])
            for i,j in enumerate(iy):
                if not c.S[j]>>5&1: b.S[i]&=~bit
        b.close(); book[x]=b
    def load_one(A,v):
        x,g=one_key(A.H[v]&15)
        assert induced(A.H,tuple(g.index(i) for i in range(4))+(v,))==book[x].H
        transfer(A,book[x],tuple(g.index(i) for i in range(4))+(v,))
    def load_two(A,v,w):
        x,y,marks=two_key(A.H,v,w)
        if (x,y) not in cache2:
            b=book[x].child(y)
            load_one(b,4); load_one(b,5); b.close()
            if x.bit_count()==1 and (y&15).bit_count()==1:
                for z in b.rr:
                    if (z&15).bit_count()!=1: continue
                    c=b.child(z)
                    ic=transfer(c,b,tuple(range(6)))
                    for j in (4,5,6): load_one(c,j)
                    c.close()
                    bit=1<<(6+b.ix[z])
                    for i,j in enumerate(ic):
                        if not c.S[j]>>6&1: b.S[i]&=~bit
                    ledger['local third marks']+=1
                b.close()
            cache2[x,y]=b
        assert induced(A.H,marks)==cache2[x,y].H
        transfer(A,cache2[x,y],marks)
    pivot=min(range(4),key=lambda i:(len(seeds(H,i)),-H[i].bit_count(),i))
    cases=seeds(H,pivot); stabilizer=[g for g in aut if g[pivot]==pivot]
    req=tuple((vacancy(i),4+i) for i in range(4))
    dig=sha256(); examples=[]; visited=set(); summary=[]
    def dfs(A,req,seq):
        if monotonic()>deadline: ledger['budget']+=1; return
        h=A.h; K=(1<<h)-1
        # The parent carried all older restrictions to this child.
        load_one(A,h-1)
        for v in range(4,h-1): load_two(A,v,h-1)
        A.close()
        if not all(A.S): why='empty placement'
        elif any(not A.S[A.it[c]]>>v&1 for c,v in req): why='marked state lost'
        else:
            choices=[]
            def consider(w,c,mode):
                if not w&K: choices.append((w.bit_count(),mode,c,w))
            for c,v in req:
                for j in A.moves(c): consider(A.S[j]&A.N[v],A.T[j],0)
            for c,s in zip(A.T,A.S): consider(s,c,1)
            if not choices: why='open kernel'
            elif h>=19: why='depth'
            else:
                _,mode,c,q=min(choices)
                labels=tuple(A.rr[j-h] for j in bits(q))
                dig.update(repr((seq,c,mode,labels)).encode())
                why='split'
                for z in labels:
                    if monotonic()>deadline: ledger['budget']+=1; continue
                    b=A.child(z); transfer(b,A,tuple(range(h)))
                    dfs(b,req+((c,h),),seq+(z,))
        ledger[why]+=1; dig.update(repr((seq,why)).encode())
        if why in ('open kernel','depth') and not examples: examples.append((seq,req))
    for m,G in cases:
        key=min(induced(G,g+tuple(4+i for i in g)) for g in stabilizer)
        if key in visited: continue
        visited.add(key)
        if monotonic()>deadline: ledger['seed not tried']+=1; continue
        A=root
        for v in range(4,8):
            b=A.child(G[v]&((1<<v)-1)); transfer(b,A,tuple(range(v)))
            if v<7:
                load_one(b,v)
                for w in range(4,v): load_two(b,w,v)
                b.close()
            A=b
        assert A.H==G
        before=ledger.copy(); dfs(A,req,(m,))
        summary.append((m,dict(ledger-before)))
    print("order-free dominating four-vertex biclique",H,"pivot",pivot,"P6-free seed masks",
          [m for m,G in cases],"orbits",len(visited),"by seed",summary,"ledger",dict(ledger),
          "first unresolved",examples,"trace digest",dig.hexdigest(),"sec",round(monotonic()-start,2),flush=True)

for H,sec in [((14,13,3,3),54),((14,13,11,7),60),((12,12,3,3),84),
              ((14,1,1,1),24),((14,1,9,5),24)]:
    experiment(H,sec)
```
