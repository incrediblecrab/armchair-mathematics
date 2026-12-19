```python
from itertools import combinations as C
from math import comb
from pathlib import Path
import tempfile, subprocess, shutil

# Change the interior order as well as both endpoints. Delete any two
# seed vertices, then interleave two chains on the remaining 23. The two
# new endpoints are unrestricted; reconstruct them by the safe-edge rule.
# Deletions missing the seed's blue K6 are impossible in every order.
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)
P = tuple(C(range(25),2))
adj = [0]*25
for k,(i,j) in enumerate(P):
    if not (seed>>k)&1:
        adj[i] |= 1<<j
        adj[j] |= 1<<i
bad = next(s for s in C(range(25),6) if all(adj[i]>>j&1 for i,j in C(s,2)))
print("blue clique, 1-based",tuple(i+1 for i in bad),"seed blue edges",
      sum(v.bit_count() for v in adj)//2,"orders per two-chain merge",comb(23,11),
      flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using ll=long long;
constexpr int ALL=(1<<25)-1;
int B[25],R[25],clique6,ordr[23],pos[25],col[25],pre[24],ch[2][12],len[2];
int ways[13][13];
vector<unsigned char> omega;
ll interiorFail,leftFail,rightFail,leaves,nodes,oneAway;
bool found=false;
int hi(int x){return 31-__builtin_clz((unsigned)x);}
int first(int x){return __builtin_ctz((unsigned)x);}

// -1 means the new minimum is the first blue neighbour of the new maximum.
// -2 means no choice of first neighbour works. P contains only processed rows.
int rightChoice(int T,int L){
    if(omega[T]<4)return -1;
    // Every red K4 in T must hit the exceptional first blue neighbour a.
    for(int u=T;u;u&=u-1){
        int a=first(u), rn=(T^(1<<a))|pre[pos[a]];
        if(omega[rn]<4 && omega[rn&L]<3)return a;
    }
    return -2;
}
void dfs(int i,int j,int S,int Tpos,int T,int L){
    if(found)return;
    nodes++;
    int n=i+j;
    if(n==23){
        int a=rightChoice(T,L);
        if(a==-2){rightFail++;return;}
        leaves++;
        cout<<"WITNESS "<<a<<" "<<T<<" "<<L;
        for(int p:ordr)cout<<" "<<p;
        cout<<endl;
        found=true; return;
    }
    for(int c=0;c<2;c++){
        int used=c?j:i;
        if(used==len[c])continue;
        int v=ch[c][used],bit=1<<v, b=col[v],ni=i+(c==0),nj=j+(c==1);
        ll mult=ways[len[0]-ni][len[1]-nj];
        // b is this column's blue-neighbour set in *position* bits.
        if((b&(b-1))&Tpos){interiorFail+=mult;continue;}
        int NL=L|((b&Tpos)?bit:0);
        if(omega[NL]>=4){leftFail+=mult;continue;}
        int hit=b&S,NT=T,NTpos=Tpos;
        if(hit){
            int p=hi(hit);
            NT|=B[v]&pre[p];
            NTpos|=b&((1<<p)-1);
        }
        // Every completion restricts to an avoiding two-endpoint
        // extension of this prefix. Its right endpoint may have to be
        // recanonicalized after deletion, which rightChoice allows.
        if(NT!=T || NL!=L){
            if(rightChoice(NT,NL)==-2){
                rightFail+=mult;
                if(n==22)oneAway++;
                continue;
            }
        }
        ordr[n]=v;pos[v]=n;pre[n+1]=pre[n]|bit;
        for(int u=B[v];u;u&=u-1)col[first(u)]|=1<<n;
        dfs(ni,nj,S|b,NTpos,NT,NL);
        for(int u=B[v];u;u&=u-1)col[first(u)]^=1<<n;
        if(found)return;
    }
}
int main(){
    for(int i=0;i<25;i++){
        cin>>B[i];R[i]=ALL^B[i]^(1<<i);
    }
    cin>>clique6;
    omega.resize(1<<25);
    for(int m=1;m<=ALL;m++){
        int i=first(m),r=m&(m-1);
        omega[m]=max((int)omega[r],1+omega[r&R[i]]);
    }
    if(omega[ALL]!=4)return 2;
    for(int i=0;i<=12;i++)for(int j=0;j<=12;j++)
        ways[i][j]=(i&&j)?ways[i-1][j]+ways[i][j-1]:1;
    auto start=chrono::steady_clock::now();
    for(int rev: {0,3,1,2})for(int family=0;family<2;family++){
        int done=0;
        interiorFail=leftFail=rightFail=nodes=leaves=oneAway=0;
        for(int u=0;u<25;u++)for(int v=u+1;v<25;v++){
            if(!(((1<<u)|(1<<v))&clique6))continue;
            len[0]=len[1]=0;
            int k=0;
            for(int w=0;w<25;w++)if(w!=u && w!=v){
                int c=family?(k%2):(k>=11);
                ch[c][len[c]++]=w;
                k++;
            }
            for(int c=0;c<2;c++)if(rev>>c&1)reverse(ch[c],ch[c]+len[c]);
            dfs(0,0,0,0,0,0);
            if(found){
                cout<<"source omissions "<<u+1<<" "<<v+1<<" family "<<family
                    <<" reversal "<<rev<<endl;
                return 0;
            }
            done++;
            if(interiorFail+leftFail+rightFail+leaves != (ll)done*ways[11][12])
                return 3;
            if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>206){
                cout<<"partial family "<<family<<" reversal "<<rev<<" pairs "<<done
                    <<" accounted "<<(ll)done*ways[11][12]<<endl;
                return 0;
            }
        }
        cout<<"family "<<family<<" reversal "<<rev<<" omission pairs "<<done
            <<" exact projected order counts: interiorAP "<<interiorFail
            <<" leftK5 "<<leftFail<<" noRightChoice "<<rightFail<<" witnesses "<<leaves
            <<" DFS nodes "<<nodes<<" right failures at last row "<<oneAway<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    root=Path(td)
    (root/"merge.cc").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-O3","-std=c++17",str(root/"merge.cc"),"-o",str(root/"merge")],
                   check=True)
    data=" ".join(map(str,adj+[sum(1<<i for i in bad)]))+"\n"
    proc=subprocess.run([str(root/"merge")],input=data,text=True,
                        stdout=subprocess.PIPE,check=True)
    print(proc.stdout,flush=True)
    for line in proc.stdout.splitlines():
        if not line.startswith("WITNESS "): continue
        a,T,L,*order=map(int,line.split()[1:])
        assert len(order)==len(set(order))==23
        first25=1 if a==-1 else order.index(a)+2
        B={(i+2,j+2) for i,j in C(range(23),2) if adj[order[i]]>>order[j]&1}
        B.update((1,i+2) for i,v in enumerate(order) if not (L>>v)&1)
        B.add((first25,25))
        B.update((i+2,25) for i,v in enumerate(order) if i+2>first25 and not (T>>v)&1)
        V=range(1,26)
        k5=sum(all(p not in B for p in C(s,2)) for s in C(V,5))
        ap6=sum({(x,f),(b,f),(b,e),(c,e),(c,d)}<=B for x,b,c,d,e,f in C(V,6))
        mask=sum(1<<k for k,p in enumerate(C(V,2)) if p not in B)
        print("direct full certificate: first neighbour",first25,
              "red K5 / 53130",k5,"blue AP6 / 177100",ap6,"red mask",hex(mask),flush=True)
        assert k5==ap6==0
```
