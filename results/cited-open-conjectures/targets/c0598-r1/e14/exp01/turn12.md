```python
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import base64, gzip, hashlib, json, tempfile

# Export the two deduplication cases as portable certificates. This checker
# uses neither fixed-point implementation nor their compatibility matrices.
# A certificate row lists a labelled cop move and induced paths which cover
# every rejected fresh reply. Equal-type passing is handled explicitly.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def mask(seq):
    a=0
    for i in seq: a|=1<<i
    return a

def seed(m):
    A=[0]*12
    pairs=list(combinations(range(5),2))
    E=([(i,i+1) for i in range(6)]+[(i,i+7) for i in range(5)]
       +[(6,i+7) for i in range(5)]
       +[(x+7,y+7) for j,(x,y) in enumerate(pairs) if m>>j&1])
    for i,j in E:A[i]|=1<<j;A[j]|=1<<i
    return tuple(A)

def ext(A,t):
    return tuple(a|(((t>>i)&1)<<len(A)) for i,a in enumerate(A))+(t,)

def induced(A,p):
    return len(p)==len(set(p))==8 and all(
        bool(A[p[i]]>>p[j]&1)==(j==i+1) for i in range(8) for j in range(i+1,8))

@lru_cache(None)
def haspath(A):
    def dfs(v,L,avail):
        if L==8:return True
        follow=avail&A[v]; future=avail&~A[v]
        return any(dfs(w,L+1,future) for w in bits(follow))
    return any(dfs(i,1,((1<<len(A))-1)^(1<<i)) for i in range(len(A)))

def rules(B):
    # Removing a fresh vertex from an induced P8 leaves a P7 or two paths.
    n=len(B)
    for S in combinations(range(n),7):
        U=mask(S)
        deg=[(B[x]&U).bit_count() for x in S]
        if max(deg)>2:continue
        ends=mask(x for x,d in zip(S,deg) if d<2)
        left=U;f=[]
        while left&ends:
            x=next(bits(left&ends));p=[]
            while True:
                p.append(x);left^=1<<x
                if not left&B[x]:break
                x=next(bits(left&B[x]))
            f.append(tuple(p))
        if left or len(f)>2:continue
        def ori(p):return (p,) if len(p)==1 else (p,p[::-1])
        if len(f)==1:
            for p in ori(f[0]):yield U,1<<p[-1],p+(n,)
        else:
            for p in ori(f[0]):
                for q in ori(f[1]):yield U,(1<<p[-1])|(1<<q[0]),p+(n,)+q

initial={
    267:((1,2,3,4,5),7,(1,2,10,3,6)),
    571:((0,1,3,4,5),9,(0,1,2,4,5)),
}
def row(C,r,M):return (tuple(C),r,tuple(M))
proof={
 (267,912):[
  row([0,1,2,3,4],6,[1,2,3,4,12]),
  row([1,2,3,4,12],6,[0,3,10,4,12]),
  row([1,2,3,4,12],4077,[0,3,10,4,12])],
 (267,2993):[
  row([0,1,2,4,5],10,[7,0,1,11,4]),
  row([0,1,4,7,11],10,[0,1,4,6,11]),
  row([0,1,4,7,11],1109,[0,1,4,6,11]),
  row([0,1,4,7,11],5205,[0,1,4,6,11]),
  row([0,1,4,6,11],5805,[1,8,4,6,11]),
  row([1,4,6,8,11],5805,[0,4,10,6,11])],
 (571,512):[
  row([0,1,2,4,5],12,[0,8,1,5,6]),
  row([0,1,5,6,8],12,[0,1,4,7,9]),
  row([0,1,5,6,8],4621,[0,1,4,7,9])],
 (571,768):[row([0,1,2,4,5],12,[0,8,1,3,4])],
}
for t in (904,968):
    proof[571,t]=[
      row([0,1,3,4,5],9,[1,8,2,11,4]),
      row([1,2,4,8,11],525,[0,1,3,9,7]),
      row([1,2,4,8,11],4621,[0,1,3,9,7])]

def encode_row(A,c,r,mv):
    n=len(A)
    assert c==tuple(sorted(c)) and len(c)==len(mv)==5
    assert all(x==y or A[x]>>y&1 for x,y in zip(c,mv))
    assert not haspath(A)
    if r<n:
        assert all(r!=x and not A[r]>>x&1 for x in c)
        B=A;adj=A[r]|1<<r
    else:
        assert not (r-n)&mask(c)
        B=ext(A,r-n);adj=r-n
        assert not haspath(B)
    V=mask(mv);guard=V
    for v in mv:guard|=A[v]
    kids=list(bits(adj&~guard))
    raw=[u for u in range(1<<n) if not u&V and (r>=n or u>>r&1)]
    concrete=[u if r<n else u|(1<<n) for u in raw]
    rejected=0
    for i,(u,t) in enumerate(zip(raw,concrete)):
        can_pass=r>=n and u==r-n
        if not can_pass and haspath(ext(B,t)):rejected|=1<<i
        else:kids.append(n+u)
    allbits=(1<<len(raw))-1
    columns=[sum(1<<i for i,t in enumerate(concrete) if t>>v&1) for v in range(len(B))]
    paths={}
    for U,x,p in rules(B):
        h=allbits
        for v in bits(U):
            h&=columns[v] if x>>v&1 else ~columns[v]
            if not h:break
        if not h:continue
        assert not h&~rejected
        p=min(p,p[::-1])
        if h not in paths or p<paths[h]:paths[h]=p
    remaining=rejected;cover=[]
    while remaining:
        h,p=min(paths.items(),key=lambda z:(-(remaining&z[0]).bit_count(),z[1]))
        assert remaining&h
        cover.append(''.join(format(v,'x') for v in p));remaining&=~h
    # Replay the compressed certificate on the actual order-13/14/15
    # extensions by checking all 28 adjacencies of each applicable path.
    certpaths=[tuple(int(s,16) for s in word) for word in cover]
    for i,t in enumerate(concrete):
        host=ext(B,t)
        assert any(induced(host,p) for p in certpaths)==bool(rejected>>i&1)
    return dict(c=c,r=r,m=mv,k=sorted(kids),p=cover), (len(raw),rejected.bit_count(),len(cover))

def previous_required():
    return {(tuple(range(5)),6)} | {
         (tuple(x for x in range(6) if x!=j),7+j) for j in range(5)}

work=Path(tempfile.mkdtemp(prefix="p8-export-"))
for m,rootrow in initial.items():
    A=seed(m)
    rr,rt=encode_row(A,*rootrow)
    expected=sorted(t for mm,t in proof if mm==m)
    assert rr["k"]==[12+t for t in expected]
    assert rootrow[:2] in previous_required()
    bundle={"mask":m,"root":rr,"branches":{}}
    print("MASK",m,"root raw/rejected/cover-paths",rt,"witness domains",expected)
    for t in expected:
        B=ext(A,t)
        dag=[];stats=[]
        for item in proof[m,t]:
            p,s=encode_row(B,*item);dag.append(p);stats.append(s)
        allowed=previous_required()|{(tuple(sorted(rr["m"])),12)}
        assert (dag[0]["c"],dag[0]["r"]) in allowed
        # The order printed is topological: every legal reply reaches a
        # strictly later certified row; every terminal row has no safe reply.
        lookup={(p["c"],p["r"]):j for j,p in enumerate(dag)}
        seen={0};rank={}
        for j in reversed(range(len(dag))):
            p=dag[j];D=tuple(sorted(p["m"]))
            children=[lookup[D,k] for k in p["k"]]
            assert all(i>j for i in children)
            rank[j]=1+max((rank[i] for i in children),default=0)
        for j,p in enumerate(dag):
            assert j in seen
            seen.update(lookup[tuple(sorted(p["m"])),k] for k in p["k"])
        print(" branch",t,"depth",rank[0],"rows",len(dag),
              "raw/rejected/cover-paths summed across rows",tuple(map(sum,zip(*stats))),
              "first move",dag[0]["m"],"first path",dag[0]["p"][0])
        bundle["branches"][t]=dag
    data=json.dumps(bundle,sort_keys=True,separators=(",",":")).encode()
    compressed=gzip.compress(data,mtime=0)
    (work/f"{m}.json.gz").write_bytes(compressed)
    print("Portable JSON gzip/base85",m,"sha256(uncompressed)",hashlib.sha256(data).hexdigest(),
          base64.b85encode(compressed).decode(),flush=True)

# Reconcile only explicit sets, not guessed memberships in the prior 104.
game_closed={5,7,23,27,37,38,39,54,55,59,71,87,90,91,100,103,107,116,118,123,133,135,165,166,167,182,183,228,231,244,246,263,265,267,310,311,319,344,346,347,358,359,361,363,374,379,391,393,438,439,447,456,457,486,487,489,502,513,514,515,530,531,538,563,576,579,592,594,595,602,611,619,627,771,786,787,792,794,795,803,809,811,815,834,835,850,851,867,875,883,943}
ac={5,7,11,15,23,59,71,87,133,135,143,263,391,538,792,794}
extra={31,74,75,79,95,110,111,238,239,328,329,330,331,333,335,351,375,463,503,523,527,539,543,575,586,587,591,603,623,777,799,827,831,842,959}
ties={47,119,247,269,271,635,779,813,873,937,941,968}
ledger=set()
for name,group in [("root pair",ac),("plain first choice",game_closed),("audited 267/571",set(initial)),
                   ("fixed-point support",extra),("alternative minima",ties),("transfer",{840}),("forced singletons",{856})]:
    print("Additions among the 203 positive-domain labels:",name,len(group-ledger))
    ledger|=group
assert len(ledger)==144 and {267,571}<=ledger
print("Distinct exclusions",780+41+len(ledger),"remaining",203-len(ledger),
      "net additional exclusions over the old 941, at least",780+41+len(ledger)-941)
```
