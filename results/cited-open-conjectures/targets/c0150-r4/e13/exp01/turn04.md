```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess
import time
import numpy as np

started = time.monotonic()
M = 2**61 - 1
N = 5_469_566_585
K = 23
counts = [0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973]
bymax = [0,1,14,300,6722,130812,1452935,9809476,41464285,119458625,
         302637885,537014838,830821035,1274970432,2351799225]
assert sum(bymax) == N
H = {}
for q, expected in [(3,220255215141307650),(9,581955272533040274)]:
    den = [1-q**j for j in range(1,30)]
    assert prod(den) % M == expected != 0
    H[q] = [0] + [pow(x,-1,M) for x in den]

def parse(code):
    pos = 0
    def node():
        nonlocal pos
        if code[pos:pos+1] != "(":
            raise ValueError(f"expected '(' at {pos}")
        pos += 1
        children = []
        while code[pos:pos+1] == "(":
            children.append(node())
        if code[pos:pos+1] != ")":
            raise ValueError(f"expected ')' at {pos}")
        pos += 1
        return tuple(children)
    t = node()
    if pos != len(code):
        raise ValueError(f"trailing characters at {pos}")
    return t

# Independent edge-subset DP: leave the root component open; close the
# child's component if its connecting edge is omitted, or merge with sign -1.
def evaluate(t, h, mod):
    def dp(node):
        a = [0,1]
        for u in node:
            b = dp(u)
            closed = sum(x*y for x,y in zip(b,h)) % mod
            new = [x*closed for x in a] + [0]*(len(b)-1)
            for i in range(1,len(a)):
                for j in range(1,len(b)):
                    new[i+j] -= a[i]*b[j]
            a = [x % mod for x in new]
        return a
    a = dp(t)
    if len(a) != 30:
        raise ValueError(f"tree has {len(a)-1} vertices")
    return sum(x*y for x,y in zip(a,h)) % mod

previous = [
    (6616591489752640,1795706495377372918,"((((((())()()))))(((())(())(())())())((()()()))((()))(()))"),
    (6616591489752640,203927549600218138,"((((((((()())(()))())))())())(((()))((())))(()())(())()())"),
    (84824027463650804,581967390708702499,"((((((()())()))(())(())))((((()())())()))((()())())((())))"),
    (84824027463650804,2206028542218071003,"(((((((()()))))))((((()())(())))(())(()))(((()))()()()()))"),
    (147196362556767733,942212484494111371,"(((((((()()()))())))())((((())(())()))())((())(()))((())))"),
    (147196362556767733,989269939428076829,"(((((((()))()())())())())(((((())))((())()))()())(())(()))"),
]
previous_ok = True
for p3,p9,c in previous:
    try:
        tree = parse(c)
        actual = tuple(evaluate(tree,H[q],M) for q in (3,9))
        if actual != (p3,p9):
            previous_ok = False
            print("Earlier printed code disagrees:",c,"computed",actual,"reported",(p3,p9),flush=True)
    except ValueError as exc:
        previous_ok = False
        print("Invalid earlier code:",c,str(exc),flush=True)
print("Independent verification of six earlier printed codes:",previous_ok,flush=True)

st, en = [0]*15, [0]*15
size, children, rows = [], [], []
def forests(rem, cap, low=0):
    if not rem:
        yield ()
        return
    if rem <= cap:
        for i in range(max(low,st[rem]),en[rem]):
            yield (i,)
    for i in range(low,en[min(cap,rem//2)]):
        for rest in forests(rem-size[i],cap,i):
            yield (i,)+rest

for s in range(1,15):
    st[s] = len(size)
    for ids in forests(s-1,s-1):
        a = [1]
        for i in ids:
            b = rows[i]
            out = [0]*(len(a)+len(b)-1)
            for k,x in enumerate(a):
                for j,y in enumerate(b):
                    out[k+j] += x*y
            a = [x%M for x in out]
        assert len(a) == s
        rows.append([sum(x*y for x,y in zip(a,H[3][1:]))%M]+[-x%M for x in a])
        children.append(ids)
        size.append(s)
    en[s] = len(size)
    assert en[s]-st[s] == counts[s]

@cache
def branch_code(i):
    return "("+"".join(sorted(map(branch_code,children[i])))+")"

def exact_difference(t,u):
    # At weights <=406, each individual series coefficient is bounded by the
    # number of unrestricted weak compositions. Base B therefore has no carries.
    bits = 1 + comb(406+28,28).bit_length()
    B = 1 << bits
    modulus = B**407
    h = [0]+[sum(1 << (bits*k) for k in range(0,407,j)) for j in range(1,30)]
    a,b = (evaluate(v,h,modulus) for v in (t,u))
    d = [((a>>(bits*k))&(B-1))-((b>>(bits*k))&(B-1)) for k in range(407)]
    for j in range(1,30):
        for k in range(406,j-1,-1):
            d[k] -= d[k-j]
    return d

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using U=uint64_t; using W=__uint128_t;
constexpr U M=(1ULL<<61)-1,N=5469566585ULL;
int st[15],en[15],leftB,rightB;
U h[30],cnt[15];vector<int> sz;vector<array<U,15>> Q;vector<U> wanted;
void ck(bool b,const char* s){if(!b){cerr<<s<<endl;abort();}}
inline U red(W x){
    U y=(U(x)&M)+(U(x>>61)&M)+U(x>>122);
    y=(y&M)+(y>>61);return y>=M?y-M:y;
}
struct Sink{
    FILE* f=nullptr;vector<U> buf;
    void flush(){if(!buf.empty()){ck(fwrite(buf.data(),8,buf.size(),f)==buf.size(),"write");buf.clear();}}
    void push(U x){buf.push_back(x);if(buf.size()==8192)flush();}
};
struct Scan{
    int tid,ids[30];U lo,hi,pos=0,done=0,kept=0;array<Sink,512> out;
    Scan(int t,U a,U b):tid(t),lo(a),hi(b){}
    template<int S,bool Find> void emit(int d){
        int first=max(st[S],d?ids[d-1]:0);U base=pos;pos+=en[S]-first;
        if(pos<=lo || base>=hi)return;
        U a[30]={1},w[S+1];int deg=0;
        for(int t=0;t<d;++t){
            int id=ids[t],s=sz[id];const U* v=Q[id].data();
            for(int j=deg+s;j>=0;--j){
                W x=0;for(int z=max(0,j-deg);z<=min(s,j);++z)x+=W(v[z])*a[j-z];
                a[j]=red(x);
            }
            deg+=s;
        }
        ck(deg==28-S,"prefix degree");
        for(int j=0;j<=S;++j){
            W x=0;for(int k=0;k<=deg;++k)x+=W(a[k])*h[j+k+1];w[j]=red(x);
        }
        int begin=first+int(max(base,lo)-base),end=first+int(min(pos,hi)-base);
        for(int i=begin;i<end;++i){
            W x=0;const U* v=Q[i].data();for(int j=0;j<=S;++j)x+=W(v[j])*w[j];
            U y=red(x),rank=base+(i-first);
            if constexpr(Find){
                if(find(wanted.begin(),wanted.end(),y)!=wanted.end()){
                    cout<<rank<<" "<<y;for(int t=0;t<d;++t)cout<<" "<<ids[t];cout<<" "<<i<<"\n";
                }
            }else{
                int b=int(y>>52);
                if(leftB<=b && b<rightB){
                    out[b].push(((y&((1ULL<<52)-1))<<10)|(rank>>23));++kept;
                }
            }
        }
        done+=end-begin;
    }
    template<int S,bool Find> void forest(int rem,int low,int d){
        if(!rem){emit<S,Find>(d);return;}
        if(rem<=S)for(int i=max(low,st[rem]);i<en[rem];++i){ids[d]=i;emit<S,Find>(d+1);}
        for(int i=low;i<en[min(S,rem/2)];++i){ids[d]=i;forest<S,Find>(rem-sz[i],i,d+1);}
    }
    template<int S,bool Find> void group(){
        U base=pos;
        if(pos+cnt[S]<=lo)pos+=cnt[S];
        else if(pos<hi){forest<S,Find>(28-S,0,0);ck(pos==base+cnt[S],"class total");}
        if constexpr(S<14){if(pos<hi)group<S+1,Find>();}
    }
    template<bool Find> void run(){
        if constexpr(!Find)for(int b=leftB;b<rightB;++b){
            string p=to_string(tid)+"-"+to_string(b);
            out[b].f=fopen(p.c_str(),"wb");ck(out[b].f,"open");out[b].buf.reserve(8192);
        }
        group<1,Find>();ck(done==hi-lo,"interval count");
        if constexpr(!Find)for(int b=leftB;b<rightB;++b){out[b].flush();ck(!fclose(out[b].f),"close");}
    }
};
int main(int argc,char** argv){
    ifstream f("branches",ios::binary);f.exceptions(ios::badbit|ios::failbit);
    f.read((char*)st,sizeof(st));f.read((char*)en,sizeof(en));f.read((char*)cnt,sizeof(cnt));
    f.read((char*)(h+1),29*8);Q.resize(en[14]);f.read((char*)Q.data(),Q.size()*sizeof(Q[0]));
    sz.resize(en[14]);for(int s=1;s<=14;++s)fill(sz.begin()+st[s],sz.begin()+en[s],s);
    if(string(argv[1])=="find"){
        U chunk=stoull(argv[2]);for(int j=3;j<argc;++j)wanted.push_back(stoull(argv[j]));
        Scan a(0,chunk<<23,min(N,(chunk+1)<<23));a.run<true>();return 0;
    }
    leftB=stoi(argv[2]);rightB=stoi(argv[3]);ck(0<=leftB && leftB<rightB && rightB<=512,"buckets");
    Scan a(0,0,N/2),b(1,N/2,N);thread t([&](){a.run<false>();});b.run<false>();t.join();
    cout<<a.done+b.done<<" "<<a.kept+b.kept<<endl;
}
'''

with TemporaryDirectory(prefix="ps29-",dir=".") as name:
    w = Path(name).resolve()
    table = np.zeros((len(size),15),dtype="<u8")
    for i,r in enumerate(rows):
        table[i,:len(r)] = r
    with (w/"branches").open("wb") as f:
        for a,typ in [(st,"<i4"),(en,"<i4"),(bymax,"<u8"),(H[3][1:],"<u8")]:
            np.asarray(a,dtype=typ).tofile(f)
        table.tofile(f)
    del rows, table
    (w/"engine.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","-march=native","-pthread","engine.cpp","-o","engine"],
                   cwd=w,check=True)
    stripes = ([(0,64)] if not previous_ok else []) + [(a,a+112) for a in range(64,512,112)]
    worst = 0
    for left,right in stripes:
        elapsed = time.monotonic()-started
        if worst and elapsed+max(40,1.3*worst) > 280:
            print("Next unprocessed bucket:",left,"of 512",flush=True)
            break
        assert shutil.disk_usage(w).free > (8*N*(right-left)//512) + 6*2**30
        t0 = time.monotonic()
        visited,kept = map(int,subprocess.check_output(
            ["./engine","scan",str(left),str(right)],cwd=w).split())
        assert visited == N
        print("Scanned",visited,"trees for buckets",left,right,"retained",kept,
              "scan seconds",round(time.monotonic()-t0,2),flush=True)
        adj = Counter()
        targets = defaultdict(set)
        pooled = 0
        for b in range(left,right):
            parts = []
            for t in (0,1):
                p = w/f"{t}-{b}"
                assert p.stat().st_size%8 == 0
                parts.append(np.fromfile(p,dtype="<u8"))
                p.unlink()
            a = np.concatenate(parts)
            del parts
            pooled += a.size
            a.sort()
            suffix = a >> 10
            for j in np.flatnonzero(suffix[1:]==suffix[:-1]):
                y = (b<<52)|int(suffix[j])
                adj[y] += 1
                for x in (a[j],a[j+1]):
                    targets[int(x)&1023].add(y)
            del a,suffix
        assert pooled == kept
        hits = defaultdict(list)
        for chunk,values in sorted(targets.items()):
            lines = subprocess.check_output(
                ["./engine","find",str(chunk),*map(str,sorted(values))],cwd=w,text=True)
            for line in lines.splitlines():
                rank,y,*ids = map(int,line.split())
                assert rank>>K == chunk and y in values
                assert ids == sorted(ids) and sum(size[i] for i in ids)==28
                code = "("+"".join(sorted(map(branch_code,ids)))+")"
                t = parse(code)
                assert evaluate(t,H[3],M)==y
                v9 = evaluate(t,H[9],M)
                print("Verified hit:",rank,y,v9,code,flush=True)
                hits[y].append((rank,v9,code))
        assert set(hits)==set(adj)
        pairs = survivors = zeros = 0
        for y,group in sorted(hits.items()):
            assert len(group)==adj[y]+1
            assert len({c for _,_,c in group})==len({r for r,_,_ in group})==len(group)
            for (_,v,c),(_,v2,c2) in combinations(group,2):
                pairs += 1
                if v==v2:
                    survivors += 1
                    diff = exact_difference(parse(c),parse(c2))
                    nz = [(k,x) for k,x in enumerate(diff) if x]
                    if nz:
                        print("Exact rejection:",c,c2,"first nonzero cleared coefficient",nz[0],flush=True)
                    else:
                        zeros += 1
                        print("COUNTEREXAMPLE:",c,c2,"cleared integer coefficients [0..406] = 407 zeros",flush=True)
        duration = time.monotonic()-t0
        print("COMPLETE",left,right,"pooled",pooled,"distinct",pooled-sum(adj.values()),
              "tied values",len(hits),"tied pairs",pairs,"q9 survivors",survivors,
              "exact zeros",zeros,"seconds",round(duration,2),flush=True)
        worst = max(worst,duration)
```
