```python
import base64, itertools, struct, subprocess, tempfile, time, zlib
from pathlib import Path
from array import array
from collections import Counter, defaultdict
from functools import reduce, lru_cache
from operator import and_
from pysat.solvers import Solver

packed="""eNol1s1qG1cUAGDJph7X2rg/Tk1NoIG2TCxPaNKdvVGQlZoYg2RXiaKJQGBcxlYnGIz3pX2B0pUfIVD8DqWrQjelUDCU7kcZzzt07mctPh2O7j1zz1xprhqN8Fpo5K28tcoPudmotpNx0sgH7f6PMj/zF/7WyNIs/V38F/9m1ejV+aSZjKsXnWY2ztKTOq4/aSaN+r15zV4zbgQfcosJ56zYaQa77PN2IXi6GMz5cMlcXnPOivGKMdxiwjkr9lvBN7xdVf8D9Zl9pM7HMmvie6qx4C0r9j4JTnjK+NNgmwmvWLBkxfUNXbPLHve4zwP2ecQhR0w54ZTHPGHGGXOe84KXjD+zWhYs2XlgPUyZfWHMl8HDtrlfmcuCJTuPzeWIU249MWtbzN0d+9Vxr1hwzuouv+vqPV0weWYk56yYfaPac/WZ8JYVn+4HX/GUcV8XTPiIU77lnyxYsmI80C+77HGP+zxgn0cccsSUE055zBNmPOWMOc95wUvGh7pgwoIlK2ZHwTPOmDP+1lwm7PAH/sS3/JV/8B/e8F/+x4IlK64N3QdmnDHn+ovgBmNuss2EVyz4jiUrNl6qww3G7LDLHve4zwP2ecQhR0w54ZTHPGHGGXOe84KXvOJ7o+AyW1zjfcZsM2HBkhXXX7kiZ8wZe65uss27J+0jXrHgO5a8ZcX11F1ilz3ucZ8H7POQRxxyxJQTTnnME2ac8XvmPOcFLxm/1gsTFixZMZuoxpzJ1KdMvtMjq9rJ3dUjZ03klImcMpFTJpowv3PRyCUjmUbiZfkVMYcPjGcVB2dfB9vhmRYVLNl7amR4akXXz9R5LhN+s5FfYuT7FoV9nEThrt5fCfuYt+zm4ztvGHan8zJLV5fynWQcL4XzuloK528e1b0vB7P3a6MQqxA5nVfywWynXvsgHyy2tjbrTCsfrI+DGW/YTbv1iR4vBNssWDJekWf8RMyCJeNteX4+3jVr1yxxi9sy273Wdf3foRdW2RqKz1qhozOZsPp5/R7W/z9ybQfd"""
exc=list(struct.iter_unpack("<HHH",zlib.decompress(base64.b64decode(packed))))
assert len(exc)==371
def norm(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)
def digits(x,n):
    return tuple(x>>(3*i)&7 for i in reversed(range(n)))
def enc(t):
    return sum(c<<(3*i) for i,c in enumerate(reversed(t)))
def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m^=b
D=list(itertools.permutations(range(4),2));di={t:i for i,t in enumerate(D)}
states=sorted({norm(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
ids={t:i for i,t in enumerate(states)}
opts=[int(x,16) for x in "182 300180603000000 14000000000064040 18003000000000000000 180160000000000000 800080800000 20050010210c30 1400c005000000382".split()]
H="300180603000000 1400a00300306d9eb 38e1c701f8f00000 14000a02d5035231c30 1dc03e01e87c05000000 181438e0c300d8f66c7c 1c1c38e18501b007dbf3 c18170afb57bb7a00382 1c1c30e1c70178f7f46c 1dc17d0bd85bc007dc78 c0dd45ee383a3f06d868 1dc1bb6df377def00000 d55dfdefe861fec00000 1c1df8efc0703f0703f3 1dc1f80ff871c7c71c70 c1ddc6cc3f7e1d37ec5c dd9df8edb75bf0a7fdf3 ddd5fdaff87bf7c61be3"
perm=[[ids[norm([x for j in p for x in t[2*j:2*j+2]])] for t in states] for p in itertools.permutations(range(3))]
mins=sorted({sum(1<<p[i] for i in bits(m)) for p in perm for m in (int(x,16) for x in H.split())})
groups=[[] for _ in range(7)];groups[0]=[opts[0]]
for m in mins:
    if m&opts[0]==opts[0]:continue
    h=next(h for h in range(1,7) if m&opts[h]==opts[h])
    groups[h].append(m)
print("bare-compatible minima",sum(m&opts[0]==opts[0] for m in mins),"domains after sending those to bare",
      [(len(g),hex(reduce(and_,g)) if g else None) for g in groups],flush=True)

# Recompute the actual preimages of minimal weaker pentagon projections.
# Only options 0..6 are necessary: option 7 already contains bare.
ws=set()
for v in itertools.product(range(12),repeat=5):
    t=norm(tuple(c for j in v for c in D[j]))
    ws.add(tuple(di[t[i:i+2]] for i in range(0,10,2)))
src=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint16_t;using L=uint64_t;using M=array<U,12>;constexpr int W=10376,K=(W+63)/64;using F=array<L,K>;
M T[12][7];F rows[16807];int freq[W],sz[16807],code_[16807],rev_[12];
M mul(const M&a,const M&b){M r{};for(int i=0;i<12;i++){int t=a[i];while(t){r[i]|=b[__builtin_ctz(t)];t&=t-1;}}return r;}
M tr(const M&a){M b{};for(int i=0;i<12;i++){int t=a[i];while(t){b[__builtin_ctz(t)]|=1<<i;t&=t-1;}}return b;}
bool hit(const M&a,const M&b){for(int i=0;i<12;i++)if(a[i]&b[i])return true;return false;}
using P2=array<M,49>;using P3=array<M,343>;map<array<int,2>,P2> two_;map<array<int,3>,P3> three_;
const P2&two(int a,int b){auto [it,f]=two_.try_emplace({a,b});if(f)for(int i=0;i<7;i++)for(int j=0;j<7;j++)it->second[7*i+j]=mul(T[a][i],T[b][j]);return it->second;}
const P3&three(int a,int b,int c){auto [it,f]=three_.try_emplace({a,b,c});if(f){auto&x=two(a,b);for(int i=0;i<49;i++)for(int j=0;j<7;j++)it->second[7*i+j]=tr(mul(x[i],T[c][j]));}return it->second;}
bool sub(const F&a,const F&b){for(int i=0;i<K;i++)if(a[i]&~b[i])return false;return true;}
int main(){ifstream f("tables");for(auto&j:rev_)f>>j;for(int m=0;m<7;m++)for(int i=0;i<12;i++)for(int j=0;j<12;j++)for(int k=0;k<12;k++){int t;f>>t;if(t)T[k][m][rev_[i]]|=1<<j;}
 ifstream wf("words");for(int h=0;h<W;h++){array<int,5>w;for(auto&v:w)wf>>v;auto&a=two(w[0],w[1]);auto&b=three(w[2],w[3],w[4]);int n=0;for(auto&x:a)for(auto&y:b){if(hit(x,y)){rows[n][h/64]|=1ULL<<(h%64);sz[n]++;freq[h]++;}n++;}}
 vector<int> o(16807);iota(o.begin(),o.end(),0);for(int r:o){int z=r;for(int i=0;i<5;i++){code_[r]|=(z%7)<<(3*i);z/=7;}}sort(o.begin(),o.end(),[](int a,int b){return tie(sz[a],a)<tie(sz[b],b);});vector<vector<int>>by(W);
 ofstream out("nonminimal");int sm=0;for(int r:o){int wit=-1;for(int k=0;k<K&&wit<0;k++){L a=rows[r][k];while(a&&wit<0){int j=64*k+__builtin_ctzll(a);a&=a-1;for(int s:by[j])if(sub(rows[s],rows[r])){wit=s;break;}}}
 if(wit>=0){out<<code_[r]<<" "<<code_[wit]<<"\n";sm++;}else{int z=-1;for(int i=0;i<W;i++)if((rows[r][i/64]>>(i%64)&1)&&(z<0||freq[i]<freq[z]))z=i;by[z].push_back(r);}}cout<<"nonminimal rows "<<sm<<endl;}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    (p/"words").write_text("\n".join(" ".join(map(str,w)) for w in sorted(ws)))
    with (p/"tables").open("w") as f:
        print(*(di[d[::-1]] for d in D),file=f)
        for m in opts[:7]:
            print(*(int(bool(m&(1<<ids[norm(a+b+c)]))) for a,b,c in itertools.product(D,repeat=3)),file=f)
    subprocess.run(["./s"],cwd=p,check=True)
    mapping=[tuple(map(int,row.split())) for row in (p/"nonminimal").read_text().splitlines()]
print("extra pentagon rows (row, dominated minimum)",mapping,flush=True)
assert len(mapping)==11
pre=defaultdict(list)
for r,s in mapping:pre[s].append(r)
assert all(a not in dict(mapping) and b not in dict(mapping) for c,a,b in exc)
todo=sorted({(c,x,y) for c,a,b in exc for x in [a]+pre[a] for y in [b]+pre[b]
             if all(h<7 and groups[h] for h in digits(c,4)+digits(x,5)+digits(y,5))})
print("lifted exception boxes",len(todo),flush=True)

A=(0,1,2,9,7);B=(5,4,3,10,12);C=(13,6,8,11)
vs=C+A+B
order={13:(6,8,11),6:(13,0,5),8:(13,1,10),11:(13,9,4)}
for P,ext in ((A,(6,8,3,11,12)),(B,(6,11,2,8,7))):
    for i,v in enumerate(P):order[v]=(P[i-1],P[(i+1)%5],ext[i])
ends={(v,u):3*v+i for v in range(14) for i,u in enumerate(order[v])}
local={v:tuple(j for u in order[v] for j in (ends[v,u],ends[u,v])) for v in range(14)}
assert len(ends)==42 and all(len(set(e))==6 for e in local.values())
base=[];counter=0
def new():
    global counter
    counter+=1;return counter
X=[[new() for _ in range(4)] for j in range(42)]
for rr in X:
    base.append(rr)
    for i,j in itertools.combinations(rr,2):base.append([-i,-j])
a,b=ends[0,1],ends[1,0];base.extend(([X[a][0]],[X[b][1]]))
@lru_cache(None)
def eq(i,j):
    z=new()
    for a,b in zip(X[i],X[j]):
        base.extend(([-a,-b,z],[-z,-a,b]))
    return z
st={}
for v in range(14):
    rr=local[v]
    for s,t in enumerate(states):
        if max(t)>=4:continue
        z=st[v,s]=new()
        reps=[]
        for i,k in enumerate(t):
            if k<len(reps):base.append([-z,eq(*sorted((rr[i],rr[reps[k]])))])
            else:reps.append(i)
        for i,j in itertools.combinations(reps,2):base.append([-z,-eq(*sorted((rr[i],rr[j])))])
sol=Solver(name="g4",bootstrap_with=base)
@lru_cache(None)
def guard(v,m):
    z=new();sol.add_clause([-z]+[st[v,s] for s in bits(m)]);return z
stats=Counter();failures=[]
@lru_cache(None)
def check(masks):
    stats["SAT calls"]+=1
    aa=[guard(v,m) for v,m in zip(vs,masks)]
    if not sol.solve(assumptions=aa):
        uc=set(sol.get_core());return False,tuple(i for i,j in enumerate(aa) if j in uc)
    pos=set(x for x in sol.get_model() if x>0)
    labels=[next(c for c,x in enumerate(rr) if x in pos) for rr in X]
    ss=tuple(ids[norm(tuple(labels[j] for j in local[v]))] for v in vs)
    assert all(m>>s&1 for m,s in zip(masks,ss))
    return True,ss
@lru_cache(None)
def certify(dom):
    masks=tuple(reduce(and_,z) for z in dom)
    good,uc=check(masks)
    if good:
        stats["witness boxes"]+=1
        return True
    stats["intersection rejections"]+=1
    sites=[i for i in uc if len(dom[i])>1]
    if not sites:
        failures.append(tuple(z[0] for z in dom))
        return False
    # In the conflict, choose a split with large guaranteed new state sets.
    splits=[]
    for i in sites:
        z=dom[i]
        for s in bits(reduce(int.__or__,z)^masks[i]):
            lo=tuple(m for m in z if m>>s&1);hi=tuple(m for m in z if not(m>>s&1))
            if not hi or not lo:continue
            score=sum((reduce(and_,h)^masks[i]).bit_count()*len(h) for h in (lo,hi))/len(z)
            splits.append((score,min(len(lo),len(hi))/len(z),-i,lo,hi))
    _,_,ii,lo,hi=max(splits);i=-ii
    return all(certify(dom[:i]+(h,)+dom[i+1:]) for h in (lo,hi))

start=time.monotonic();done=0
for c,a,b in todo:
    if not (c or a or b):continue
    t=digits(c,4)+digits(a,5)+digits(b,5);ds=tuple(tuple(groups[h]) for h in t)
    if not certify(ds):
        print("actual four rejection",c,a,b,[hex(m) for m in failures[-1]],flush=True);break
    done+=1
    if done%100==0 or time.monotonic()-start>200:
        print("resolved",done,"box",(c,a,b),"stats",dict(stats),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>208:break
print("resolved nonzero boxes",done,"of",len(todo)-1,"rejections",len(failures),"stats",dict(stats),flush=True)
if done==len(todo)-1 and not failures:
    bare=opts[0]
    assert not check((bare,)*14)[0]
    one=sum(check(tuple(m if v==u else bare for v in vs))[0] for u in range(14) for m in mins if m&bare==bare)
    print("virtual-all-bare escape, certified single active choices",one,"of",14*sum(m&bare==bare for m in mins))
sol.delete()
```
