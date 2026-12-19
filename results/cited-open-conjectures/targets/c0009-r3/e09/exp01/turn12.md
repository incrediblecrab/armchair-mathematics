```python
import itertools as I
import pathlib, subprocess, tempfile
import numpy as np

# Positive control for the 97-edge case: use the same search on the five
# single-vertex deletions, then restore the vertex in every possible gap.
src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using Row=array<int,5>;
constexpr int blue[]={24,20,10,5,3};
int target,N,lefts[5],word[22],sol[22],sub[5],ns;
struct D{vector<Row> next;int root;};
D d[32];
vector<Row> go;
map<Row,int> uniqs;
long long visits;
bool found;
int dfs(int k,const int*dp,const int*state){
    ++visits;
    if(k==N){
        if(target==31){found=true;copy(word,word+k,sol);}
        return 1;
    }
    Row out{};
    for(int t=0;t<5;t++)if(lefts[t]){
        int ds[5],nx[22],col=1;bool ok=true;
        for(int i=0;i<ns;i++){
            int s=sub[i];
            ds[i]=(s>>t&1)?d[s].next[state[i]][t]:state[i];
            if(!ds[i]){ok=false;break;}
        }
        if(!ok)continue;
        for(int i=k-1;i>=0;i--){
            nx[i]=dp[i];
            if(!(blue[t]>>word[i]&1)){
                int a=1+col,b=1+dp[i];
                if(max(a,b)>=10){ok=false;break;}
                nx[i]=max(nx[i],a);col=max(col,b);
            }
        }
        if(!ok)continue;
        nx[k]=1;word[k]=t;--lefts[t];out[t]=dfs(k+1,nx,ds);++lefts[t];
        if(found)return 1;
    }
    if(out==Row{}||target==31)return 0;
    auto it=uniqs.find(out);if(it!=uniqs.end())return it->second;
    int j=go.size();go.push_back(out);uniqs.emplace(out,j);return j;
}
int main(){
    for(int del=0;del<5;del++){
        for(auto &x:d)x=D{};
        found=false;visits=0;
        int W[]={4,4,5,5,4};--W[del];
        bool dead=false;
        for(int sz=3;sz<=5&&!dead;sz++)for(int s=1;s<32&&!dead;s++)if(__builtin_popcount((unsigned)s)==sz){
            int redEdges=0;
            for(int i=0;i<5;i++)for(int j=0;j<i;j++)
                if((s>>i&1)&&(s>>j&1)&&!(blue[i]>>j&1))redEdges++;
            if(sz==3&&redEdges<2)continue;
            target=s;ns=N=0;
            int states[5]{},dp[22]{};
            for(int i=0;i<5;i++){
                lefts[i]=(s>>i&1)?W[i]:0;N+=lefts[i];
                int z=s^(1<<i);
                if((s>>i&1)&&!d[z].next.empty()){states[ns]=d[z].root;sub[ns++]=z;}
            }
            go.assign(2,Row{});uniqs.clear();
            int root=dfs(0,dp,states);d[s]={move(go),root};
            if(!root)dead=true;
        }
        printf("%d %lld ",del,visits);
        if(found){for(int i=0;i<21;i++)printf("%d",sol[i]);}
        else printf("-");
        puts("");
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    p=pathlib.Path(tmp)
    (p/"control.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"control.cpp"),"-o",str(p/"control")],check=True)
    lines=subprocess.check_output([str(p/"control")],text=True).splitlines()
print("deleted class / search nodes / avoiding word, if any")
print("\n".join(lines))
adj=(24,20,10,5,3)
P=np.array((0,9,1,8,2,7,3,6,4,5))
def make_sets(n,k):
    return np.array(list(I.combinations(range(n),k)),dtype=np.uint8)
S={n:make_sets(n,10) for n in (21,22)}
T={n:make_sets(n,3) for n in (21,22)}
def count(w):
    n=len(w)
    blue=np.array([[bool(adj[a]>>b&1) for b in w] for a in w])
    i,j,k=T[n].T
    tri=np.count_nonzero(blue[i,j]&blue[j,k]&blue[i,k])
    paths=[]
    for rank in (P,9-P):
        red=np.ones(len(S[n]),dtype=bool)
        for a,b in zip(rank,rank[1:]):
            red &= ~blue[S[n][:,a],S[n][:,b]]
        paths.append(int(np.count_nonzero(red)))
    return int(blue.sum()//2),int(tri),*paths
for line in lines:
    de,_,text=line.split()
    if text=="-":continue
    w=list(map(int,text))
    result=count(w)
    print("control",de,text,"blue edges / blue triangles / ordinary / reflected",result,
          "triples / ten-sets",len(T[21]),len(S[21]))
    assert result[1:]==(0,0,0)
    restores=[count(w[:g]+[int(de)]+w[g:]) for g in range(22)]
    assert all(m==97 and tr==0 and a+b>0 for m,tr,a,b in restores)
    print("restoring the deleted twin: path counts by gap 0..21",[(a,b) for _,_,a,b in restores],
          "triples / ten-sets per gap",len(T[22]),len(S[22]))
    break
```
