```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
from pathlib import Path

# Test arbitrary triangle-free extensions, not just extensions by C5 twins.
# The anchors are ordered induced subgraphs of the explicit K31 avoider.
# A new vertex's blue neighbors among the anchors lie in two nonadjacent
# blue classes, hence in the blue neighborhood of one of five C5 types.
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <vector>
using B=unsigned char;
using V=B __attribute__((vector_size(32)));
using W=std::array<B,64>;
using U=unsigned long long;
using Bits=uint32_t;
using Clock=std::chrono::steady_clock;
static Clock::time_point deadline;
static U roots,partial,optimistic,repairs,leaves,lowedges;
static Bits witness[32];
static W hitword;
static int H;
static const B original[31]={2,3,2,3,2,3,2,3,2,3,2,3,1,1,1,1,1,1,1,4,0,4,0,0,4,0,4,4,0,0,4};

static inline V load(const B*p){V v;std::memcpy(&v,p,32);return v;}
static inline V shift(V x){
    return __builtin_shufflevector(x,x,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,
                                          17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0);
}
static inline void step(V &l,V &r,V red){
    V y=shift(l),a=(r+1)&red,b=(y+1)&red;
    l=(y>a)?y:a;r=(r>b)?r:b;
}
static bool possible(const W&w,int n){
    V u=load(w.data()),c=u&7,l=(u^u)+1,r=l;
    for(int k=1;k<n;k++){
        V v=load(w.data()+k),d=v&7,z=(c>d)?c-d:d-c;
        V red=((z<2)|(z>3)) & (((u&v)&8)==0);
        step(l,r,red);
        if(k>=13&&(l[0]>13||r[n-k-1]>13))return false;
    }
    return true;
}
static bool maybeBlue(int a,int b){
    int d=std::abs((a&7)-(b&7));
    return (a&b&8)||d==2||d==3;
}
static inline Bits bit(int i){return Bits(1)<<i;}
struct Repair{
    Bits adj[32]{},fixed[32]{};
    alignas(32) B red[32][32]{};
    int edges=0;
    void change(int i,int j,bool add){
        adj[i]^=bit(j);adj[j]^=bit(i);
        int a=std::min(i,j),b=std::max(i,j);
        red[b-a][a]=add?0:255;
        edges+=add?1:-1;
    }
    bool ranks()const{
        V l{};l+=1;V r=l;
        for(int k=1;k<32;k++){
            step(l,r,load(red[k]));
            if(k>=13&&(l[0]>13||r[31-k]>13))return false;
        }
        return true;
    }
    bool walk(){
        if((++repairs&65535)==0&&Clock::now()>=deadline)throw 1;
        if(edges<190){lowedges++;return false;}
        if(!ranks())return false;
        int ei[3],ej[3],best=4;
        for(int i=0;i<32&&best>1;i++){
            Bits js=adj[i] & ~((bit(i)-1)|bit(i));
            while(js&&best>1){
                int j=__builtin_ctz(js);js&=js-1;
                Bits ks=adj[i]&adj[j]&~((bit(j)-1)|bit(j));
                while(ks){
                    int k=__builtin_ctz(ks);ks&=ks-1;
                    int a[3]={i,j,i},b[3]={j,k,k},count=0;
                    for(int t=0;t<3;t++)count+=!(fixed[a[t]]&bit(b[t]));
                    if(!count)return false;
                    if(count>=best)continue;
                    best=count;int c=0;
                    for(int t=0;t<3;t++)if(!(fixed[a[t]]&bit(b[t]))){
                        ei[c]=a[t];ej[c++]=b[t];
                    }
                    if(best==1)break;
                }
            }
        }
        if(best==4){
            leaves++;std::copy_n(adj,32,witness);return true;
        }
        if(edges==190){lowedges++;return false;}
        // Partition by the first non-fixed edge of this triangle made red.
        for(int t=0;t<best;t++){
            int i=ei[t],j=ej[t];
            change(i,j,false);
            if(walk())return true;
            change(i,j,true);
            fixed[i]|=bit(j);fixed[j]|=bit(i);
        }
        for(int t=0;t<best;t++){
            int i=ei[t],j=ej[t];
            fixed[i]^=bit(j);fixed[j]^=bit(i);
        }
        return false;
    }
    bool solve(const W&w){
        for(int i=0;i<32;i++)for(int j=i+1;j<32;j++){
            if(maybeBlue(w[i],w[j])){
                adj[i]|=bit(j);adj[j]|=bit(i);edges++;
                if(!((w[i]|w[j])&8)){fixed[i]|=bit(j);fixed[j]|=bit(i);}
            }else red[j-i][i]=255;
        }
        return walk();
    }
};
static W insert(const W&w,int n,int pos,int type){
    W v=w;std::memmove(v.data()+pos+1,v.data()+pos,n-pos);
    v[pos]=8+type;return v;
}
struct Anchor{
    int m,allowed[33]{};
    bool dfs(const W&w,int used,int mingap){
        if((++partial&16383)==0&&Clock::now()>=deadline)throw 1;
        if(used==H){
            optimistic++;Repair r;
            if(r.solve(w)){hitword=w;return true;}
            return false;
        }
        for(int g=mingap;g<=m;g++)for(int t=0;t<5;t++)if(allowed[g]>>t&1){
            W v=insert(w,m+used,g+used,t);
            if((!used||possible(v,m+used+1))&&dfs(v,used+1,g))return true;
        }
        return false;
    }
    bool solve(const std::vector<B>&base){
        W w{};m=base.size();std::copy(base.begin(),base.end(),w.begin());
        for(int g=0;g<=m;g++)for(int t=0;t<5;t++)
            if(possible(insert(w,m,g,t),m+1))allowed[g]|=1<<t;
        return dfs(w,0,0);
    }
};
int main(){
    deadline=Clock::now()+std::chrono::seconds(252);
    std::set<std::vector<B>> bases{{original,original+31}};
    for(H=1;H<=7;H++){
        roots=partial=optimistic=repairs=leaves=lowedges=0;
        bool partialrun=false,hit=false;
        try{
            for(auto &base:bases){
                if(Clock::now()>=deadline)throw 1;
                Anchor a;if(a.solve(base)){hit=true;break;}roots++;
            }
        }catch(int){partialrun=true;}
        printf("%s new=%d anchors_completed=%llu/%zu insertion_nodes=%llu "
               "optimistic_full=%llu triangle_search_nodes=%llu triangle_free_leaves=%llu "
               "edge_budget_rejects=%llu\n",hit?"HIT":partialrun?"PARTIAL":"EXHAUSTED",
               H,roots,bases.size(),partial,optimistic,repairs,leaves,lowedges);
        fflush(stdout);
        if(hit){
            printf("ROWS");for(int i=0;i<32;i++)printf(" %08x",witness[i]);puts("");
            printf("ORDER");for(int i=0;i<32;i++)printf(" %d",int(hitword[i]));puts("");
            break;
        }
        if(partialrun)break;
        std::set<std::vector<B>> next;
        for(auto &b:bases)for(size_t i=0;i<b.size();i++){
            auto a=b;a.erase(a.begin()+i);next.insert(a);
        }
        bases.swap(next);
    }
}
"""

def exact(rows):
    n=len(rows)
    blue={(i,j) for i,j in it.combinations(range(n),2) if rows[i]>>j&1}
    assert all(bool(rows[j]>>i&1)==((i,j) in blue) for i,j in it.combinations(range(n),2))
    L,R={},{}
    for d in range(n):
        for i in range(n-d):
            j=i+d
            if not d:
                L[i,j]=R[i,j]=1
                continue
            x,y=R[i,j-1],L[i+1,j]
            L[i,j],R[i,j]=(y,x) if (i,j) in blue else (max(y,x+1),max(x,y+1))
    tri=sum((i,j) in blue and (i,k) in blue and (j,k) in blue
            for i,j,k in it.combinations(range(n),3))
    mask=sum(1<<p for p,e in enumerate(it.combinations(range(n),2)) if e in blue)
    marked=[(i,j) for i,j in sorted(blue) if rows[i].bit_count()==rows[j].bit_count()==13]
    print("n",n,"edges",len(blue),"ranks",max(L.values()),max(R.values()),
          "blue triangles",tri,"/",math.comb(n,3),"mask",hex(mask),
          "first degree-13 marked edge",next(iter(marked),None),flush=True)
    assert tri==0 and max(max(L.values()),max(R.values()))<=13

base=(2,3)*6+(1,)*7+(4,0,4,0,0,4,0,4,4,0,0,4)
exact([sum(1<<j for j,y in enumerate(base) if abs(x-y) in (2,3)) for x in base])
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"extension.cpp").write_text(src)
    exe=str(path/"extension")
    subprocess.run([shutil.which("clang++") or shutil.which("g++"),"-O3","-march=native",
                    "-std=c++17",str(path/"extension.cpp"),"-o",exe],check=True)
    proc=subprocess.Popen([exe],stdout=subprocess.PIPE,text=True)
    for line in proc.stdout:
        print(line,end="",flush=True)
        if line.startswith("ROWS "):
            rows=[int(z,16) for z in line.split()[1:]]
            exact(rows)
            for i,j in it.combinations(range(32),2):
                if not rows[i]>>j&1 and not rows[i]&rows[j]:
                    rows[i]|=1<<j;rows[j]|=1<<i
            assert all((rows[i]>>j&1) or rows[i]&rows[j] for i,j in it.combinations(range(32),2))
            print("after saturation:",flush=True)
            exact(rows)
    assert proc.wait()==0
```
