```python
from itertools import combinations
from pathlib import Path
import tempfile, subprocess, shutil, networkx as nx

G = nx.from_graph6_bytes(b"GhI[aS")
B = [[int(G.has_edge(i,j)) for j in range(8)] for i in range(8)]
S = []
for inds in combinations(range(13),5):
    s = ''.join('1' if i in inds else 'X' for i in range(13))
    if s <= s[::-1]:
        S.append(s)
assert len(S)==651

# Search the lift and the core together, prefix by prefix. This permits charging
# the *full graph's* rank-excess budget of 10 even on very short prefixes.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using clk=chrono::steady_clock;
int B[9][9],w[48],remn[8],prof,seedid,complete=0;
string seed;
uint8_t row_[48][48];
long long nodes=0,tries=0,over=0,cost=0,future=0,look=0,capcut=0;
long long level[33]={};
clk::time_point t0;
struct Stop{};struct Found{};
int elapsed(){return chrono::duration_cast<chrono::seconds>(clk::now()-t0).count();}

bool append(int j,int c,const uint8_t* old,uint8_t* out,int& ex,int& high){
    int y=1;
    for(int i=j-1;i>=0;--i){
        int x=old[i];
        if(!B[w[i]][c]){
            if(x>=13||y>=13)return false;
            ex+=max(0,abs(x-y)-1);
            out[i]=max(x,1+y); y=max(y,1+x);
        }else out[i]=x;
    }
    out[j]=1;high=y;return true;
}

// Any remaining monochromatic red clique lies after the prefix. Treat its
// letters as identical and blue to a prefix type unless *all* are red to it.
vector<int> cliques;
bool cliquetest(int n,int mask,int size){
    uint8_t a[33],b[33];copy(row_[n],row_[n]+n,a);
    int flags[33];
    for(int i=0;i<n;++i){
        flags[i]=1;
        for(int m=mask;m;m&=m-1)if(B[w[i]][__builtin_ctz((unsigned)m)]){flags[i]=0;break;}
    }
    // Within the appended clique its kth vertex has initial L rank k.
    for(int k=1;k<=size;++k){
        int y=k;
        for(int i=n-1;i>=0;--i){
            int x=a[i];
            if(flags[i]){
                if(x==13||y==13)return false;
                b[i]=max(x,1+y);y=max(y,1+x);
            }else b[i]=x;
        }
        copy(b,b+n,a);
    }
    return true;
}
bool projection(int n,int s){
    uint8_t a[48],b[48];copy(row_[n],row_[n]+n,a);
    for(int h=s;h<13;++h){
        int c=seed[h]=='1'?1:8;
        int ex=0,y=0;
        if(!append(n,c,a,b,ex,y))return false;
        w[n++]=c;copy(b,b+n,a);
    }
    return true;
}

// For a future column of type c, every red crossing edge (i,c)
// consumes >=2 in the pair of row/column rank increments. The row can
// give at most 13-R[i,p-1] in TOTAL to all remaining columns.
// Hall inequalities for subsets of future column types: their capacity
// is <=12 each, less any unavoidable internal red-clique increments.
// Here we use only the crossing edges, so no unknown internal order is assumed.
bool capacity(int n){
    int ct[8]={};
    for(int i=0;i<n;++i)++ct[w[i]];
    int bestmask=0;
    for(int c=0;c<8;++c)if(remn[c]){
        int ne=0;for(int a=0;a<8;++a)if(!B[a][c])ne+=ct[a];
        if(ne>6)bestmask|=1<<c;
    }
    if(!bestmask)return true;
    int mandatory=0,available=0;
    int adj[8]={};
    for(int c=0;c<8;++c)if(bestmask>>c&1){
        available+=12*remn[c];
        for(int a=0;a<8;++a)if(!B[a][c])adj[a]+=remn[c];
    }
    for(int i=0;i<n;++i)
        mandatory+=max(0,2*adj[w[i]]-(13-int(row_[n][i])));
    return mandatory<=available;
}
void dfs(int n,int s,int used){
    ++nodes;++level[n];
    if((nodes&32767)==0&&elapsed()>=225)throw Stop();
    if(n==32){
        cout<<"WITNESS ";for(int i=0;i<32;++i)cout<<w[i];cout<<endl;throw Found();
    }
    if(n>=8){
        if(!projection(n,s)){++future;return;}
        if(n>=12&&!capacity(n)){++capcut;return;}
        for(int m:cliques){
            int size=0,alive=0;
            for(int q=m;q;q&=q-1){
                int c=__builtin_ctz((unsigned)q);
                if(remn[c]){alive|=1<<c;size+=remn[c];}
            }
            if(size && !cliquetest(n,alive,size)){++look;return;}
        }
    }
    for(int c=0;c<8;++c)if(remn[c]){
        int iss=(c==1||c==5||c==6);
        if(iss&&(s==13||seed[s]!=(c==1?'1':'X')))continue;
        ++tries;
        int e=0,y=0;
        if(!append(n,c,row_[n],row_[n+1],e,y)){++over;continue;}
        int u=used+e+min(13,n+1)-y;
        if(u>10){++cost;continue;}
        w[n]=c;--remn[c];dfs(n+1,s+iss,u);++remn[c];
    }
}
int main(){
    for(int i=0;i<8;++i)for(int j=0;j<8;++j)cin>>B[i][j];
    for(int i=0;i<8;++i)B[i][8]=B[8][i]=B[i][5]||B[i][6];
    B[8][8]=0;
    for(int m=1;m<256;++m){
        bool ok=true;
        for(int i=0;i<8;++i)for(int j=0;j<i;++j)
            if((m>>i&1)&&(m>>j&1)&&B[i][j])ok=false;
        if(ok)cliques.push_back(m);
    }
    sort(cliques.begin(),cliques.end(),[](int a,int b){
        return __builtin_popcount((unsigned)a)>__builtin_popcount((unsigned)b);
    });
    vector<string> seeds;string z;while(cin>>z)seeds.push_back(z);
    t0=clk::now();
    try{
        for(seedid=0;seedid<(int)seeds.size();++seedid){
            seed=seeds[seedid];
            for(prof=3;prof<=4;++prof){
                int r[]={5,5,5,5,2,prof,8-prof,2};copy(r,r+8,remn);
                dfs(0,0,0);++complete;
            }
            if(seedid<3||seedid%25==24)
                cout<<"closed seed "<<seedid<<" nodes "<<nodes<<endl;
        }
    }catch(const Stop&){cout<<"CUTOFF "<<seedid<<" "<<seed<<" k="<<prof<<endl;}
    catch(const Found&){}
    cout<<"completed_seed_profiles "<<complete<<" nodes "<<nodes<<" trials "<<tries
        <<" rank "<<over<<" budget "<<cost<<" forced_seed "<<future<<" clique "<<look
        <<" capacity "<<capcut<<endl;
    cout<<"nodes_by_prefix_length";for(auto x:level)cout<<" "<<x;cout<<endl;
}
'''
cc = shutil.which('c++') or shutil.which('g++')
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'q.cc').write_text(src)
    subprocess.run([cc,'-O3','-std=c++17',str(p/'q.cc'),'-o',str(p/'q')],check=True,timeout=30)
    inp=' '.join(str(x) for r in B for x in r)+'\n'+'\n'.join(S)+'\n'
    out=subprocess.run([str(p/'q')],input=inp,text=True,capture_output=True,check=True,timeout=245).stdout
    print(out,end='')
    for l in out.splitlines():
        if l.startswith('WITNESS '):
            w=list(map(int,l.split()[1]));k=w.count(5)
            assert k in (3,4) and [w.count(i) for i in range(8)]==[5,5,5,5,2,k,8-k,2]
            n=len(w);lo=[[1]*n for _ in w];hi=[[1]*n for _ in w]
            for d in range(1,n):
                for i in range(n-d):
                    j=i+d
                    lo[i][j]=max((1+hi[i+1][h] for h in range(i+1,j+1) if not B[w[i]][w[h]]),default=1)
                    hi[i][j]=max((1+lo[h][j-1] for h in range(i,j) if not B[w[h]][w[j]]),default=1)
            ranks=max(map(max,lo)),max(map(max,hi))
            tri=sum(B[a][b]*B[b][c]*B[c][a] for a,b,c in combinations(w,3))
            print("independent least/greatest ranks",ranks,"blue triangles",tri,"/4960")
            assert max(ranks)<=13 and tri==0
```
