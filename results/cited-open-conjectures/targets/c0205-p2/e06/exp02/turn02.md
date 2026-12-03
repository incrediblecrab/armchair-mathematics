```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, factorial
from pathlib import Path
from tempfile import TemporaryDirectory, NamedTemporaryFile
import base64, json, shutil, struct, subprocess, zlib

# Generate connected simple cubic cores by expansions. Independently certify
# completeness by comparing the labelled mass against a degree-sequence count.
source = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using G=array<unsigned,16>;
using Ed=pair<int,int>;
int n;
map<string,pair<G,int>> db[17];
string best;
G normal;
int multiplicity;
void add(G& g,int a,int b){g[a]|=1u<<b;g[b]|=1u<<a;}
void del(G& g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
vector<Ed> edges(const G&g,int k){
    vector<Ed> out;
    for(int u=0;u<k;u++)for(int v=u+1;v<k;v++)
        if(g[u]>>v&1)out.emplace_back(u,v);
    return out;
}
void canon(const G&g,array<unsigned,16> cells,int nc){
    // Equitable refinement; order each split by the number of neighbours.
    for(;;){
        bool change=false;
        for(int j=0;j<nc && !change;j++){
            unsigned s=cells[j];
            array<unsigned,16> next{};
            int pos=0;
            for(int i=0;i<nc;i++){
                unsigned m=cells[i];
                if(!(m&(m-1))){next[pos++]=m;continue;}
                unsigned buckets[4]={};
                for(unsigned q=m;q;q&=q-1){
                    int v=__builtin_ctz(q);
                    buckets[__builtin_popcount(g[v]&s)]|=1u<<v;
                }
                for(unsigned b:buckets)if(b)next[pos++]=b;
            }
            if(pos!=nc){change=true;nc=pos;cells=next;}
        }
        if(!change)break;
    }
    if(nc==n){
        G a{};string key(2*n,'\0');
        int newidx[16];
        for(int i=0;i<n;i++)newidx[__builtin_ctz(cells[i])]=i;
        for(int i=0;i<n;i++){
            for(unsigned q=g[__builtin_ctz(cells[i])];q;q&=q-1)
                a[i]|=1u<<newidx[__builtin_ctz(q)];
            key[2*i]=char(a[i]>>8);key[2*i+1]=char(a[i]&255);
        }
        if(best.empty()||key<best){best=key;normal=a;multiplicity=1;}
        else if(key==best)multiplicity++;
        return;
    }
    int t=-1,small=17;
    for(int i=0;i<nc;i++){
        int k=__builtin_popcount(cells[i]);
        if(k>1&&k<small){t=i;small=k;}
    }
    unsigned m=cells[t];
    auto cc=cells;
    for(int i=nc;i>t+1;i--)cc[i]=cells[i-1];
    for(unsigned q=m;q;q&=q-1){
        cc[t]=q&-q;cc[t+1]=m^cc[t];
        canon(g,cc,nc+1);
    }
}
void submit(const G&g){
    best.clear();multiplicity=0;
    array<unsigned,16> p{};p[0]=(1u<<n)-1;
    canon(g,p,1);
    db[n].emplace(best,make_pair(normal,multiplicity));
}
int main(){
    G g{};n=4;
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)add(g,i,j);
    submit(g);
    for(n=6;n<=16;n+=2){
        int a=n-2,b=n-1;
        for(auto& kv:db[n-2]){
            const G& base=kv.second.first;
            auto e=edges(base,n-2);
            for(size_t i=0;i<e.size();i++)for(size_t j=0;j<i;j++){
                G h=base;auto [u,v]=e[i];auto [x,y]=e[j];
                del(h,u,v);del(h,x,y);
                add(h,u,a);add(h,v,a);add(h,x,b);add(h,y,b);add(h,a,b);
                submit(h);
            }
        }
        for(auto& kv:db[n-4]){
            const G& base=kv.second.first;
            for(auto [u,v]:edges(base,n-4)){
                G h=base;int p=n-4,r=n-3;
                del(h,u,v);add(h,u,p);add(h,v,r);
                add(h,p,a);add(h,p,b);add(h,r,a);add(h,r,b);add(h,a,b);
                submit(h);
            }
        }
        // A bridge between subdivisions of one edge in each of two cores.
        for(int k=4;k<=n-2-k;k+=2){
            int l=n-2-k;
            for(auto& ka:db[k])for(auto& kb:db[l]){
                G base=ka.second.first;
                for(int i=0;i<l;i++)base[i+k]=kb.second.first[i]<<k;
                for(auto [u,v]:edges(ka.second.first,k))
                    for(auto [x,y]:edges(kb.second.first,l)){
                        G h=base;x+=k;y+=k;
                        del(h,u,v);del(h,x,y);
                        add(h,u,a);add(h,v,a);add(h,x,b);add(h,y,b);add(h,a,b);
                        submit(h);
                    }
            }
        }
    }
    for(n=4;n<=16;n+=2)for(auto& kv:db[n]){
        printf("%d %d",n,kv.second.second);
        for(int i=0;i<n;i++)printf(" %u",kv.second.first[i]);
        puts("");
    }
}
'''
with TemporaryDirectory() as td:
    src = Path(td)/"cores.cpp"
    exe = Path(td)/"cores"
    src.write_text(source)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    records = [tuple(map(int, line.split())) for line in
               subprocess.check_output([str(exe)], timeout=185).splitlines()]

@cache
def labelled(c1,c2,c3):
    c = [0,c1,c2,c3]
    d = max((i for i in range(1,4) if c[i]), default=0)
    if not d:
        return 1
    c[d] -= 1
    ans = 0
    for a in range(min(c[1],d)+1):
        for b in range(min(c[2],d-a)+1):
            t = d-a-b
            if t <= c[3]:
                ans += (comb(c[1],a)*comb(c[2],b)*comb(c[3],t)
                        *labelled(c[1]-a+b,c[2]-b+t,c[3]-t))
    return ans

@cache
def connected(n):
    return labelled(0,0,n)-sum(comb(n-1,k-1)*connected(k)*labelled(0,0,n-k)
                                for k in range(4,n,2))

cores = []
for n in range(4,17,2):
    rows = [r for r in records if r[0] == n]
    mass = sum(factorial(n)//r[1] for r in rows)
    print("order, core classes, recovered labelled mass, exact mass:",
          n, len(rows), mass, connected(n), flush=True)
    if n == 16:
        cores = rows

n=16
V=65535
ds=[sum(1<<v for v in s) for k in range(3) for s in combinations(range(n),k)]
assert len(ds)==137

def separated(H):
    sep=[0]*16
    cut_count=0
    for s in ds:
        rem=V^s
        cs=[]
        while rem:
            todo=seen=rem&-rem
            while todo:
                b=todo&-todo
                new=H[b.bit_length()-1]&rem&~seen
                todo=(todo^b)|new
                seen|=new
            cs.append(seen)
            rem^=seen
        if len(cs)>1:
            cut_count+=(1<<(len(cs)-1))-1
            for c in cs:
                other=V^s^c
                q=c
                while q:
                    b=q&-q
                    sep[b.bit_length()-1]|=other
                    q^=b
    return sep,cut_count

def num_match(sep):
    @cache
    def rec(m):
        if not m:
            return 1
        b=m&-m
        q=sep[b.bit_length()-1]&m
        total=0
        while q:
            v=q&-q
            total+=rec(m^b^v)
            q^=v
        return total
    t=rec(V)
    rec.cache_clear()
    return t

kept=[]
by_cuts=Counter()
has_sep=0
for _,aut,*H in cores:
    sep,cuts=separated(H)
    has_sep+=bool(cuts)
    if all(sep):
        count=num_match(sep)
        if count:
            kept.append((H,aut,count,cuts))
            by_cuts[cuts]+=1
print("cores with a separator:",has_sep,"cores admitting an eligible P:",len(kept))
print("eligible labelled P (one labelling per H):",sum(z[2] for z in kept),
      "largest single-core count:",max(z[2] for z in kept))
print("viable cores by unordered quotient cut count:",sorted(by_cuts.items()))
print("expanded largest 10 (matching count,cuts,|Aut H|):",
      sorted(((t,c,a) for H,a,t,c in kept),reverse=True)[:10])
# Keep only the screened cores for the orientation/criticality pass.
# graph6 order: (0,1),(0,2),(1,2),...
packed=bytearray()
for H,a,t,c in kept:
    word=sum(((H[i]>>j)&1)<<(j*(j-1)//2+i) for j in range(1,16) for i in range(j))
    packed+=word.to_bytes(15,"little")
blob=zlib.compress(bytes(packed),9)
with NamedTemporaryFile(prefix="cubic16-screen-",suffix=".z",dir=".",delete=False) as f:
    f.write(blob)
    print("screened catalogue:",f.name,"compressed bytes:",len(blob))
print("portable catalogue:",base64.b85encode(blob).decode())
```
