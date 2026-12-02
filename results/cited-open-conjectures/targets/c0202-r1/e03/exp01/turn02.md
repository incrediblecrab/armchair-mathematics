```python
from pathlib import Path
import tempfile, subprocess, shutil, os

w = Path(tempfile.mkdtemp(prefix="dd41-trie-"))
print("Artifact directory:", w, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
struct Node { I l,r; };
struct Pool {
    vector<Node> v{{0,0},{0,0}};
    unordered_map<U,I> tab;
    I put(I l,I r) {
        if(!(l|r)) return 0;
        U key=(U(l)<<32)|r;
        auto it=tab.find(key);
        if(it!=tab.end()) return it->second;
        I id=v.size();
        tab.emplace(key,id); v.push_back({l,r}); return id;
    }
} pool;
int n,p,k;
U mask, processed=0,ntied=0,nreject=0,npr=0;
U gray(U t){return t^(t>>1);}
U rankof(U x){for(int s=1;s<n;s*=2)x^=x>>s;return x;}
bool isfirst(U t){
    U x=gray(t);
    for(int s=1;s<n;s++){
        x=((x<<1)&mask)|(x>>(n-1));
        if(rankof(x)<t)return false;
    }
    return true;
}
struct Step{int q;bool hit;};
struct D {I all,tie;};
struct Prefix {
    int bit[44], rb[44], fail[44];
    Step tr[44][2];
    D d[44][44][2];
    bool init(U P){
        U word=gray(P);
        for(int i=0;i<p;i++){
            rb[i]=(P>>(p-1-i))&1;bit[i]=(word>>(p-1-i))&1;
        }
        fail[0]=0;
        for(int i=1;i<=p;i++){
            int b=i==1 ? -1:fail[i-1];
            while(b>=0 && bit[b]!=bit[i-1])b=b?fail[b]:-1;
            fail[i]=b+1;
        }
        for(int q=0;q<p;q++)for(int x=0;x<2;x++){
            bool bad=false;int longest=0;
            for(int j=q;;j=fail[j]){
                if(x==bit[j])longest=max(longest,j+1);
                else if(rb[j]){bad=true;break;}
                if(!j)break;
            }
            tr[q][x]={bad?-1:(longest==p ? fail[p]:longest),longest==p};
        }
        int q=0;
        for(int i=0;i<p;i++){
            Step z=tr[q][bit[i]]; if(z.q<0)return false;
            q=z.q;
        }
        return true;
    }
    I correct(I all,I tie,int h,U t){
        if(!tie)return all;
        if(!h){
            ntied++;
            if(!isfirst(t)){nreject++;return 0;}
            return 1;
        }
        Node a=pool.v[all], b=pool.v[tie];
        I l=correct(a.l,b.l,h-1,2*t);
        I r=correct(a.r,b.r,h-1,2*t+1);
        return pool.put(l,r);
    }
    I make(U P){
        if(!init(P))return 0;
        npr++;
        for(int q=0;q<p;q++){
            int st=q;bool hit=false;
            for(int i=0;i<p-1 && st>=0;i++){
                Step z=tr[st][bit[i]];
                hit|=z.hit;st=z.q;
            }
            d[0][q][0]=d[0][q][1]={I(st>=0),I(st>=0 && hit)};
        }
        for(int h=1;h<=k;h++)for(int q=0;q<p;q++)for(int prev=0;prev<2;prev++){
            D ch[2]={{0,0},{0,0}};
            for(int u=0;u<2;u++){
                Step z=tr[q][u^prev];
                if(z.q>=0){
                    ch[u]=d[h-1][z.q][u];
                    if(z.hit)ch[u].tie=ch[u].all;
                }
            }
            d[h][q][prev]={pool.put(ch[0].all,ch[1].all),pool.put(ch[0].tie,ch[1].tie)};
        }
        D res=d[k][fail[p]][P&1];
        return correct(res.all,res.tie,k,P);
    }
};
struct Sum{U count,lo,hi,bad;};
int main(int argc,char**argv){
    n=atoi(argv[1]);p=atoi(argv[2]);k=n-p;
    mask=(U(1)<<n)-1;
    Prefix f;
    vector<I> roots(1u<<p);
    for(unsigned P=0;P<roots.size();P++){
        // Only nonconstant words: first bit must be 0. Remove 0 later.
        if(P>=roots.size()/2)break;
        roots[P]=f.make(P);
        if(P && !(P%65536)){
            printf("prefix %u/%zu nodes %zu ties %llu\n",P,roots.size()/2,pool.v.size(),(unsigned long long)ntied);fflush(stdout);
        }
    }
    I *v=roots.data();
    for(unsigned z=roots.size();z>1;z/=2)
        for(unsigned j=0;j<z/2;j++)v[j]=pool.put(v[2*j],v[2*j+1]);
    I root=v[0];
    // Compact the proof to exactly the reachable rank-language nodes.
    vector<char> used(pool.v.size());used[root]=1;used[0]=used[1]=1;
    for(size_t a=pool.v.size();a-->2;)if(used[a]){
        used[pool.v[a].l]=used[pool.v[a].r]=1;
    }
    vector<I> ids(pool.v.size());
    vector<Node> compact{{0,0},{0,0}};
    ids[1]=1;
    for(size_t a=2;a<pool.v.size();a++)if(used[a]){
        ids[a]=compact.size();compact.push_back({ids[pool.v[a].l],ids[pool.v[a].r]});
    }
    root=ids[root];
    FILE* out=fopen(argv[3],"wb");
    I hdr[4]={I(n),I(p),I(compact.size()),root};
    fwrite(hdr,4,4,out);fwrite(compact.data(),sizeof(Node),compact.size(),out);fclose(out);
    vector<Sum> sums(compact.size());vector<int> ht(compact.size());
    sums[1]={1,0,0,0};
    for(size_t a=2;a<compact.size();a++){
        I l=compact[a].l,r=compact[a].r;
        int h=ht[l?l:r];if(l && r && ht[l]!=ht[r])abort();
        ht[a]=h+1;U b=U(1)<<h;
        Sum x=sums[l],y=sums[r];
        sums[a]={x.count+y.count,l?x.lo:b+y.lo,r?b+y.hi:x.hi,
            x.bad+y.bad+U(l && r && __builtin_popcountll(gray(x.hi)^gray(b+y.lo))!=1)};
    }
    auto s=sums[root];
    printf("n=%d prefix-length=%d feasible-prefixes=%llu tied-ranks=%llu rejected-after-tie=%llu working-nodes=%zu proof-nodes=%zu\n",n,p,(unsigned long long)npr,(unsigned long long)ntied,(unsigned long long)nreject,pool.v.size(),compact.size());
    printf("rank set includes zero, omits all-ones word: count=%llu lo=%llu hi=%llu bad-displayed-transitions=%llu\n",(unsigned long long)s.count,(unsigned long long)s.lo,(unsigned long long)s.hi,(unsigned long long)s.bad);
    if(n<=16){
        U cnt=0,prev=0;
        for(U t=0;t<=mask;t++){
            I a=root;
            for(int h=n;h && a;h--)a=(t>>(h-1)&1)?compact[a].r:compact[a].l;
            bool exp=gray(t)!=mask && isfirst(t);
            if(bool(a)!=exp){printf("control mismatch at %llu\n",(unsigned long long)t);return 2;}
            if(a){cnt++;prev=t;}
        }
        printf("independent direct membership control passed for every rank\n");
    }
}
'''
(w/"make.cc").write_text(src)
cc=shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-O3","-std=c++17","make.cc","-o","make"],cwd=w,check=True)
for n,p in [(8,4),(13,6),(41,19)]:
    try:
        ret=subprocess.run(["./make",str(n),str(p),f"rank{n}.dag"],cwd=w,timeout=260 if n==41 else 5)
        if ret.returncode:
            print("Program exit:",ret.returncode,flush=True)
            break
    except subprocess.TimeoutExpired:
        print("Time limit; no conclusion for n =",n,flush=True)
        break
```
