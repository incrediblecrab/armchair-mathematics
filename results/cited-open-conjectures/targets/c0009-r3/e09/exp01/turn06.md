```python
import itertools as it
import pathlib, subprocess, tempfile, time

# Exact order search on the unique 97-edge census member.  Build languages
# of extendible prefixes for its induced three- and four-class projections.
src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using Row=array<int,5>;
using U=unsigned long long;
constexpr int W[]={4,4,5,5,4}, blue[]={24,20,10,5,3};
struct Lang {vector<Row> go;int root;};
Lang langs[32];
vector<Row> go;
map<Row,int> uniq;
int target,lefts[5],word[22],sub[10],ns,N,answer[22];
U nodes,words;
bool found;
int intern(const Row& r){
    if(r==Row{})return 0;
    auto it=uniq.find(r);
    if(it!=uniq.end())return it->second;
    int j=go.size();go.push_back(r);uniq.emplace(r,j);return j;
}
int dfs(int k,const int* dp,const int* states){
    ++nodes;
    if(k==N){
        ++words;
        if(target==31){found=true;copy(word,word+k,answer);}
        return 1;
    }
    Row outgoing{};
    for(int t=0;t<5;t++)if(lefts[t]){
        int nextStates[10];bool ok=true;
        for(int i=0;i<ns;i++){
            int s=sub[i],j=states[i];
            nextStates[i]=(s>>t&1)?langs[s].go[j][t]:j;
            if(!nextStates[i]){ok=false;break;}
        }
        if(!ok)continue;
        // dp[i] is the maximum length starting at prefix vertex i on
        // the left, its next vertex chosen to the right in the old prefix.
        // col is the counterpart starting at the new right endpoint.
        int nextDP[22],col=1;
        for(int i=k-1;i>=0;i--){
            nextDP[i]=dp[i];
            if(blue[t]>>word[i]&1)continue;
            int l=1+col,r=1+dp[i];
            if(l>=10||r>=10){ok=false;break;}
            nextDP[i]=max(dp[i],l);col=max(col,r);
        }
        if(!ok)continue;
        nextDP[k]=1;word[k]=t;--lefts[t];
        outgoing[t]=dfs(k+1,nextDP,nextStates);
        ++lefts[t];
        if(found)return 1;
    }
    return target==31?0:intern(outgoing);
}
int main(){
    for(int sz=3;sz<=5;sz++)for(int s=1;s<32;s++)if(__builtin_popcount((unsigned)s)==sz){
        // A disconnected red triple has components of at most nine vertices.
        int redEdges=0;
        for(int i=0;i<5;i++)for(int j=0;j<i;j++)
            if((s>>i&1)&&(s>>j&1)&&!(blue[i]>>j&1))redEdges++;
        if(sz==3&&redEdges<2)continue;
        target=s;ns=N=0;
        int states[10]{},dp[22]{};
        for(int i=0;i<5;i++){
            lefts[i]=(s>>i&1)?W[i]:0;N+=lefts[i];
            int z=s^(1<<i);
            if((s>>i&1)&&!langs[z].go.empty()){
                states[ns]=langs[z].root;sub[ns++]=z;
            }
        }
        go.assign(2,Row{});uniq.clear();words=nodes=0;
        int root=dfs(0,dp,states);
        printf("mask=%d size=%d prefix_nodes=%llu valid_words=%llu dag_states=%zu root=%d\n",
               s,N,nodes,words,go.size(),root);fflush(stdout);
        if(found){
            printf("WORD ");for(int t:answer)printf("%d",t);puts("");return 0;
        }
        langs[s]={move(go),root};
        if(!root){printf("EXHAUSTED: induced mask %d already impossible\n",s);return 0;}
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"order.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"order.cpp"),"-o",str(p/"order")],check=True)
    start=time.monotonic()
    try:
        out=subprocess.run([str(p/"order")],capture_output=True,timeout=275,check=True).stdout.decode()
    except subprocess.TimeoutExpired as e:
        out=(e.stdout or b"").decode()+"TIME LIMIT; unfinished projection not exhausted\n"
    print(out,"seconds",round(time.monotonic()-start,2),flush=True)
    for line in out.splitlines():
        if line.startswith("WORD "):
            word=list(map(int,line.split()[1]))
            masks=(24,20,10,5,3)
            B={(i,j) for i,j in it.combinations(range(22),2) if masks[word[i]]>>word[j]&1}
            def blue(i,j):return (min(i,j),max(i,j)) in B
            triangles=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in it.combinations(range(22),3))
            counts=[0,0]
            ranks=(0,9,1,8,2,7,3,6,4,5)
            for S in it.combinations(range(22),10):
                for h,T in enumerate((S,S[::-1])):
                    counts[h]+=all(not blue(T[a],T[b]) for a,b in zip(ranks,ranks[1:]))
            print("blue edges",sorted(B),"triangles / 1540",triangles,"red paths / 646646",counts)
            assert triangles==0 and counts==[0,0]
```
