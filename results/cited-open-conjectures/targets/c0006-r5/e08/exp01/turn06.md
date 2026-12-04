```python
import shutil, subprocess, tempfile
from pathlib import Path

# Test equality on completed columns before choosing the rest of the word.
# All-inner deletion is local on an interval. A schedule with ONE outer
# column deletion is still local on a prefix: its leftmost choice only
# depends on the completed column. Both assertions fail for an outer row
# deletion, so the prefix test deliberately omits those schedules.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using Clock=chrono::steady_clock;
int n,g[11],w[11],deg[11],stepv[11],S,word[30],rr[11],cnt[11];
U pos[11],must[31];
vector<char> can;
int par[128],op[128],depth[128],child[128][3],nn,leaves[12];
U claimed[31][128],remainder[128];
uint8_t longest[31][30];
long long nodes[31],reject[5],cyl[7];
int deepest,id;
bool stopped;
Clock::time_point deadline;

void trie(){
    for(int q=0;q<12;q++){
        int node=0,b=0;
        for(int t=0;t<11;t++){
            // 0=inner column, 1=inner row, 2=outer column.
            int k=t==q?2:(b++%2);
            if(!child[node][k]){
                int v=++nn;
                child[node][k]=v;par[v]=node;op[v]=k;depth[v]=t+1;
            }
            node=child[node][k];
        }
        leaves[q]=node;
    }
}
bool saturation(int j,U blue){
    remainder[0]=blue;
    for(int v=1;v<=nn;v++){
        U z=remainder[par[v]];
        if(op[v]==1){
            U old=claimed[j-1][v];
            claimed[j][v]=old|z;
            z&=old;
        }else if(j>depth[v]){
            if(!z)return false;
            U bit=op[v]==2?(z&-z):(U(1)<<(31-__builtin_clz(z)));
            z^=bit;
        }else{
            assert(!z);
        }
        remainder[v]=z;
    }
    for(int v:leaves)if(remainder[v])return false;
    return true;
}
bool pathcheck(int j,U blue){
    int col=0;
    for(int h=j-2;h>=0;h--){
        int old=longest[j-1][h],now=old;
        if(blue>>h&1){
            now=max(old,max(2,col+1));
            if(now>=13)return false;
            col=max(col,max(2,old+1));
        }
        longest[j][h]=now;
    }
    longest[j][j-1]=0;
    return true;
}
void certificate(){
    long long l[30][30]{},r[30][30]{};
    int tri=0,red=0;
    for(int i=0;i<30;i++)for(int j=i+1;j<30;j++){
        if(g[word[i]]>>word[j]&1){
            red++;
            for(int k=0;k<i;k++)tri+=bool(g[word[k]]>>word[i]&1)&&bool(g[word[k]]>>word[j]&1);
        }else l[i][j]=r[i][j]=1;
    }
    for(int t=3;t<=13;t++)for(int d=29;d;d--)for(int i=0;i+d<30;i++){
        int j=i+d;if(g[word[i]]>>word[j]&1)continue;
        long long a=0,b=0;
        for(int h=i+1;h<j;h++){a+=r[h][j];b+=l[i][h];}
        l[i][j]=a;r[i][j]=b;
    }
    long long c=0;for(auto& row:l)for(auto x:row)c+=x;
    assert(!tri&&!c&&red==171);
    cout<<"WITNESS graph "<<id<<" word ";for(int x:word)cout<<"0123456789A"[x];
    cout<<" masks";for(int i=0;i<n;i++)cout<<" "<<g[i];
    cout<<" red "<<red<<" triangles "<<tri<<" AP13 "<<c<<endl;exit(0);
}
bool admissible(int j,int r,int x){
    return r<=max(0,j-7)&&deg[x]-r<=max(0,25-j);
}
void dfs(int p,int state){
    nodes[p]++;deepest=max(deepest,p);
    if(p==30){certificate();return;}
    if((nodes[p]&8191)==0&&Clock::now()>deadline){stopped=true;return;}
    int j=p+1;
    U bit=U(1)<<p,all=bit-1;
    for(int x=0;x<n&&!stopped;x++)if(cnt[x]<w[x]){
        int next=state+stepv[x];
        if(!can[next]||!admissible(j,rr[x],x)){reject[0]++;continue;}
        U red=pos[x];
        if(red&must[j]){reject[1]++;continue;}
        U blue=all^red;
        if(!saturation(j,blue)){reject[2]++;continue;}
        if(!pathcheck(j,blue)){reject[3]++;continue;}
        // In the pure-inner schedule all even slots eligible at each row
        // must eventually be used there. Bound the outstanding ones by
        // the number of unplaced blue neighbours of that particular row.
        bool ok=true;
        if(p>=11){
            int node=0;U slots[5];
            for(int t=0;t<10;t++){node=child[node][t%2];if(t%2)slots[t/2]=claimed[j][node];}
            for(int i=0;i<p&&ok;i++){
                int y=word[i];
                int futureBlue=(30-j)-(deg[y]-rr[y]-int(g[x]>>y&1));
                if(futureBlue>=5)continue;
                int need=0;
                for(int t=0;t<5&&2*t+2<=29-i;t++)need+=!(slots[t]>>i&1);
                ok=need<=futureBlue;
            }
        }
        if(!ok){reject[4]++;continue;}
        word[p]=x;cnt[x]++;
        for(int m=g[x];m;m&=m-1){int y=__builtin_ctz(m);rr[y]++;pos[y]^=bit;}
        dfs(j,next);
        for(int m=g[x];m;m&=m-1){int y=__builtin_ctz(m);rr[y]--;pos[y]^=bit;}
        cnt[x]--;
    }
    if(!stopped&&p<=6)cyl[p]++;
}
void setup(){
    S=1;for(int x=0;x<n;x++){
        stepv[x]=S;S*=w[x]+1;deg[x]=0;
        for(int m=g[x];m;m&=m-1)deg[x]+=w[__builtin_ctz(m)];
    }
    // can[s] is an exact suffix feasibility test for the two
    // red-neighbour inequalities, independent of prefix order.
    can.assign(S,0);can.back()=1;
    array<int,11>a{},d{};for(int x=0;x<n;x++){a[x]=w[x];d[x]=deg[x];}
    int p=30;
    for(int s=S-1;s>=0;s--){
        if(can[s])for(int x=0;x<n;x++)if(a[x]&&admissible(p,d[x],x))can[s-stepv[x]]=1;
        if(s)for(int x=0;;x++){
            int z=a[x]?-1:w[x];a[x]+=z;p+=z;
            for(int m=g[x];m;m&=m-1)d[__builtin_ctz(m)]+=z;
            if(z==-1)break;
        }
    }
}
int main(){
    trie();
    for(int j=1;j<=30;j++)for(int i=1;i<j;i++)
        if(i+j<=13||i+j>=50)must[j]|=U(1)<<(i-1);
    while(cin>>id>>n){
        for(int x=0;x<n;x++)cin>>g[x];for(int x=0;x<n;x++)cin>>w[x];
        setup();fill(nodes,nodes+31,0);fill(reject,reject+5,0);fill(cyl,cyl+7,0);
        stopped=false;deepest=0;
        deadline=Clock::now()+chrono::seconds(46);
        if(can[0])dfs(0,0);
        cout<<id<<(stopped?" PARTIAL":" EXHAUSTED")<<" maximum length "<<deepest
            <<" completed prefix cylinders at lengths 1..6";
        for(int p=1;p<=6;p++)cout<<" "<<cyl[p];
        cout<<" surviving prefixes at lengths 6..30";
        for(int p=6;p<=30;p++)cout<<" "<<nodes[p];
        cout<<" rejections capacity/wedge/schedules/AP/unfinished-row";
        for(auto t:reject)cout<<" "<<t;cout<<endl;
    }
}
"""
g8=(44,112,193,81,138,131,14,52)
g11=(92,480,1793,897,417,1554,1539,1050,30,108,228)
instances=[
    (28,g11,(1,1,1,4,1,1,4,6,1,4,6)),
    (73,g11,(1,1,1,5,1,4,2,4,1,6,4)),
    (147,g11,(1,2,1,4,1,2,4,5,1,4,5)),
    (227,g11,(1,3,4,1,4,4,1,3,4,1,4)),
    (0,g8,(1,1,5,5,5,2,5,6)),
]
inp=''.join(' '.join(map(str,(i,len(g),*g,*w)))+'\n' for i,g,w in instances)
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as d:
    p,e=Path(d)/"prefix.cpp",Path(d)/"prefix"
    p.write_text(src)
    subprocess.run([cc,"-O3","-std=c++17",str(p),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=inp,text=True,check=True,timeout=270)
```
