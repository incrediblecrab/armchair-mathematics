```python
from pathlib import Path
from importlib.util import find_spec
from shutil import which
from collections import defaultdict, Counter
from sympy.combinatorics import Permutation, PermutationGroup
from sympy import factorint

print("Offline table resources:", {p:which(p) for p in ("gap","sage","julia","magma")},
      {p:bool(find_spec(p)) for p in ("libgap","sage","gappy","juliacall","mmgroup")})
for root in (".","/usr/share/gap/pkg","/usr/local/share/gap/pkg",
             "/opt/homebrew/share/gap/pkg","/usr/local/lib/gap/pkg",
             "/usr/share/sagemath","/opt/gap/pkg"):
    d=Path(root)
    if d.is_dir():
        print("table-related entries",root, sorted(x.name for x in d.iterdir()
              if any(s in x.name.lower() for s in ("ctbl","atlas","sporad","gap","char","table"))))

N=24
one=bytes(range(N))
full=(1<<24)-1
def tab(a): return bytes.maketrans(one,a)
def mul(a,b): return b.translate(tab(a))
def inv(a):
    b=bytearray(N)
    for i,j in enumerate(a): b[j]=i
    return bytes(b)
def image(x,g):
    s=0
    while x:
        b=x&-x
        s |= 1<<g[b.bit_length()-1]
        x-=b
    return s
def sym(g): return Permutation(list(g),size=N)

# Extended binary Golay code, coordinates F_23 followed by infinity.
poly=sum(1<<i for i in (0,1,5,6,7,9,11))
basis=[(poly<<i)|(1<<23) for i in range(12)]
code={0}
for w in basis: code.update([v^w for v in code])
octads=sorted(v for v in code if v.bit_count()==8)
assert len(octads)==759
O=octads[0]
outside=[i for i in range(N) if not O>>i&1]
blocks=defaultdict(list)
for w in octads:
    if (w&O).bit_count()==4: blocks[w&O].append(w&~O)
parts=list(blocks.values())
assert len(parts)==70 and all(len(v)==4 for v in parts)
def direction(i,j):
    pair=(1<<i)|(1<<j)
    return sum(1<<k for k,B in enumerate(parts) if any(w&pair==pair for w in B))
d=direction(*outside[:2])
tr=list(one)
for i in outside:
    js=[j for j in outside if i!=j and direction(i,j)==d]
    assert len(js)==1
    tr[i]=js[0]
m24=[bytes([(i+1)%23 for i in range(23)]+[23]),
     bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0]),bytes(tr)]
assert all(image(w,g) in code for g in m24 for w in basis)
assert PermutationGroup([sym(g) for g in m24]).order()==244823040

def stabilizer(gens,x,key,target):
    # Schreier generators for the stabilizer of key(x); retain an increasing chain.
    x=key(x)
    rep={x:one}
    todo=[x]
    sel=[]
    group=PermutationGroup([sym(one)])
    while todo:
        a=todo.pop()
        for g in gens:
            b=key(image(a,g))
            r=mul(g,rep[a])
            if b not in rep:
                rep[b]=r
                todo.append(b)
            else:
                h=mul(inv(rep[b]),r)
                u=sym(h)
                if h!=one and not group.contains(u):
                    sel.append(h)
                    group=PermutationGroup([sym(z) for z in sel])
                    n=int(group.order())
                    assert target%n==0
                    if n==target: return sel
    raise AssertionError(("stabilizer",target,group.order()))

def run(name,J,T,inT,size):
    times=[tab(g) for g in J]
    db={one:-1}
    todo=[one]
    while todo:
        a=todo.pop()
        for gt in times:
            b=a.translate(gt)
            if b not in db:
                db[b]=-1
                todo.append(b)
    assert len(db)==size
    cg=[(tab(g),inv(g)) for g in T]
    reps=[]
    for a,cid in db.items():
        if cid!=-1: continue
        i=len(reps)
        db[a]=i
        q=[a]
        least=a
        while q:
            b=q.pop()
            bt=tab(b)
            for gt,gi in cg:
                v=gi.translate(bt).translate(gt)
                if db[v]==-1:
                    db[v]=i
                    q.append(v)
                    if v<least: least=v
        reps.append(least)
    members=[[] for _ in reps]
    for g,i in db.items(): members[i].append(g)
    powers=[]
    for a in reps:
        q=[one]
        at=tab(a)
        b=a
        while b!=one:
            q.append(b)
            b=b.translate(at)
        powers.append(q)
    orders=list(map(len,powers))
    inner=[i for i,a in enumerate(reps) if inT(a)]
    outer=[i for i,a in enumerate(reps) if not inT(a)]
    assert sum(len(members[i]) for i in inner)*2==size
    u=next(g for g in J if not inT(g))
    fusion=[min(i,db[mul(u,mul(a,inv(u)))]) for i,a in enumerate(reps)]
    assert all(fusion[i]==i for i in outer)
    labels={}
    for sector,ids in (("T",inner),("O",outer)):
        letter=Counter()
        for i in sorted(ids,key=lambda i:(orders[i],reps[i])):
            n=orders[i]
            labels[i]=sector+str(n)+chr(65+letter[n])
            letter[n]+=1
    print(name,"class labels: T=inner, O=outer; letters by lexicographically least zero-based image tuple within sector and order.")
    print("alpha |C| conjugate-exponents | h-source,h-class,k(h); exponents start at 1",flush=True)
    for i in sorted(range(len(reps)),key=lambda i:(not inT(reps[i]),orders[i],reps[i])):
        if orders[i]==1: continue
        isinner=i in inner
        identify=(lambda j:j) if isinner else (lambda j:fusion[j])
        pc=[identify(db[v]) for v in powers[i]]
        n=orders[i]
        w=next(((s,r) for s in range(1,n) for r in range(s+1,n) if pc[s]==pc[r]),None)
        K={}
        def k(h):
            tag=identify(db[h])
            if tag not in K:
                ht=tab(h)
                # hc is conjugate to ch, so hc in C iff ch in C.
                K[tag]=sum(db[c.translate(ht)]==i for c in members[i])
            return K[tag]
        assert k(one)==len(members[i])
        result=None
        for r,h in enumerate(powers[i][1:],1):
            if inT(h) and k(h):
                result=("power",r,labels[db[h]],k(h))
                break
        if result is None:
            ct=(size//2)//len(members[i])
            for p in sorted(factorint(ct)):
                ids=sorted((j for j in inner if orders[j]==p),key=lambda j:labels[j])
                vals=[(labels[j],k(reps[j])) for j in ids]
                if vals and all(v for l,v in vals):
                    result=("Cauchy",p,vals)
                    break
        if result is None:
            for j in (inner if isinner else outer):
                bpow=powers[j]
                m=next((m for m in range(1,len(bpow)) if identify(db[bpow[m]])==i),None)
                if m is None: continue
                for r,h in enumerate(bpow[1:],1):
                    if inT(h) and k(h):
                        result=("root",labels[j],m,r,labels[db[h]],k(h))
                        break
                if result: break
        print(name,labels[i],len(members[i]),w,result or ("power-fusion only" if w else "UNRESOLVED"))
    print(name,"DONE",len(inner)-1,"inner,",len(outer),"outer",flush=True)

D=min(w for w in code if w.bit_count()==12)
J=stabilizer(m24,D,lambda w:min(w,full^w),190080)
T=stabilizer(J,D,lambda w:w,95040)
pt=(D&-D).bit_length()-1
run("M12",J,T,lambda a:bool(D&(1<<a[pt])),190080)
J=stabilizer(m24,3,lambda w:w,887040)
T=stabilizer(J,1,lambda w:w,443520)
run("M22",J,T,lambda a:a[0]==0,887040)
```
