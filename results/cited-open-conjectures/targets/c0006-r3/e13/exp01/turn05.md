```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import os, shutil, subprocess, tempfile

# Exact path counters. Before a blue cell (i,j), r is half the longest
# even edge-count ending in row i at a larger column; c is half the
# longest odd edge-count plus 1/2, in column j at a smaller row.
# After that cell: (r,c) -> (max(r,c), max(c,r+1)), simultaneously.
# Exactly one counter increases. An increase by d spends d-1 units
# of the global edge deficit. Unlike nested peeling, these counters
# detect paths whose later edges did not survive the first peel.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <string>
using namespace std;
using A=array<int,48>;
int q,n,t,D,capC[48],capR[48],L[48],H[48],x[8],orig[8],adj[8][8];
long long nodes,leaves,dead[6];
bool timed,hit;
string witness;
chrono::steady_clock::time_point deadline;

int exact(const string &w){
    int l[48][48]={},r[48][48]={},best=1;
    for(int i=n-1;i>=0;i--){
        l[i][i]=r[i][i]=1;
        for(int j=i+1;j<n;j++){
            l[i][j]=l[i][j-1]; r[i][j]=r[i+1][j];
            if(adj[w[i]-48][w[j]-48]){
                l[i][j]=max(l[i][j],1+r[i+1][j]);
                r[i][j]=max(r[i][j],1+l[i][j-1]);
            }
        }
        best=max(best,l[i][n-1]);
    }
    return best;
}

void dfs(int a,int b,const A &row,const A &col,int waste,int holes){
    if(hit||timed)return;
    nodes++;
    if((nodes&4095)==0 && chrono::steady_clock::now()>=deadline){timed=true;return;}
    if(waste+holes>D){dead[0]++;return;}
    if(a+b==n){
        leaves++;
        string w;
        for(int i=0;i<a;i++)w+=char(48+L[i]);
        for(int j=b-1;j>=0;j--)w+=char(48+H[j]);
        if(exact(w)<=q){hit=true;witness=w;}
        return;
    }
    // Each still-unknown vertex must eventually be a column against
    // all a known rows and a row against all b known columns.
    // These two strips are disjoint from each other and the corner.
    int lb=waste+holes, base=0,blocked[8]={};
    for(int k=0;k<8;k++)if(x[k]){
        int c=0,r=0,nc=0,nr=0,wc=0,wr=0;
        for(int i=0;i<a;i++)if(adj[k][L[i]]){
            if(c>capR[i]){dead[1]++;return;}
            wc=max(wc,row[i]-nc);
            c=max(c,row[i]+1); nc++;
        }
        for(int j=0;j<b;j++)if(adj[k][H[j]]){
            if(r+1>capC[n-1-j]){dead[1]++;return;}
            wr=max(wr,col[j]-1-nr);
            r=max(r,col[j]); nr++;
        }
        if(c>t||r>=t){dead[1]++;return;}
        blocked[k]=(c==t);
        lb+=x[k]*(wc+wr);
        base+=x[k]*(c+r);
    }
    if(lb>D){dead[2]++;return;}
    // If both potential columns already have odd depth 2t-1, the
    // edge between them cannot be blue in either order.
    int coreedges=0,corecap=0;
    for(int k=0;k<8;k++)if(x[k]){
        if(blocked[k] && x[k]>1){dead[3]++;return;}
        coreedges+=x[k]*(x[k]-1)/2;
        for(int h=0;h<k;h++)if(x[h]&&adj[k][h]){
            if(blocked[k]&&blocked[h]){dead[3]++;return;}
            coreedges+=x[k]*x[h];
        }
    }
    for(int j=a;j<n-b;j++)corecap+=capR[j]+capC[j];
    if(base+coreedges>corecap){dead[4]++;return;}

    bool left=(a<=b);
    for(int k=0;k<8;k++)if(x[k]){
        if(a+b==0){
            bool canonical=true;
            for(int d:{1,-1})for(int z=0;z<8;z++){
                bool sym=true;
                for(int u=0;u<8;u++)if(orig[u]!=orig[(z+d*u+8)%8])sym=false;
                if(sym && (z+d*k+8)%8<k)canonical=false;
            }
            if(!canonical)continue;
        }
        A rr=row,cc=col;
        int e=waste,h=holes,m=0;
        bool ok=true;
        if(left){
            L[a]=k;
            for(int i=0;i<a;i++)m+=adj[k][L[i]];
            h+=max(0,capC[a]-m);
            if(e+h>D)continue;
            int r=0;
            for(int j=0;j<b;j++)if(adj[k][H[j]]){
                int c=cc[j];
                e+=max(r-c,c-r-1);
                cc[j]=max(c,r+1);r=max(r,c);
                if(cc[j]>capC[n-1-j]||r>capR[a]||e+h>D){ok=false;break;}
            }
            rr[a]=r;
        }else{
            H[b]=k;
            for(int j=0;j<b;j++)m+=adj[k][H[j]];
            h+=max(0,capR[n-1-b]-m);
            if(e+h>D)continue;
            int c=0;
            for(int i=0;i<a;i++)if(adj[k][L[i]]){
                int r=rr[i];
                e+=max(r-c,c-r-1);
                rr[i]=max(r,c);c=max(c,r+1);
                if(rr[i]>capR[i]||c>capC[n-1-b]||e+h>D){ok=false;break;}
            }
            cc[b]=c;
        }
        if(ok){
            x[k]--;
            dfs(a+left,b+!left,rr,cc,e,h);
            x[k]++;
            if(hit||timed)return;
        }
    }
}

int main(){
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)
        adj[i][j]=(min(abs(i-j),8-abs(i-j))<=2);
    int ms;
    while(cin>>q>>ms){
        n=0;t=q/2;
        for(int i=0;i<8;i++){cin>>x[i];orig[i]=x[i];n+=x[i];}
        int m=0,total=0;
        for(int i=0;i<8;i++){
            m+=x[i]*(x[i]-1)/2;
            for(int j=0;j<i;j++)m+=adj[i][j]*x[i]*x[j];
        }
        for(int i=0;i<n;i++){
            capC[i]=min({t,i,n-i});capR[i]=min({t-1,i,n-1-i});
            total+=capC[i]+capR[i];
        }
        D=total-m;nodes=leaves=0;timed=hit=false;witness="";
        fill(dead,dead+6,0);
        auto start=chrono::steady_clock::now();
        deadline=start+chrono::milliseconds(ms);
        A z{};dfs(0,0,z,z,0,0);
        cout<<(hit?"HIT":(timed?"TIMEOUT":"EXCLUDED"))<<" D="<<D
            <<" nodes="<<nodes<<" leaves="<<leaves<<" rejected=";
        for(int i=0;i<5;i++)cout<<(i?",":"")<<dead[i];
        if(hit)cout<<" word="<<witness<<" score="<<exact(witness);
        cout<<endl;
    }
}
'''

def profiles(q):
    if q==16: return [((1,)*8,(5,)*8)]
    n=5*q//2
    P=[]
    for h in combinations_with_replacement(range(8),q//2):
        s=tuple(h.count(i) for i in range(8))
        if max(s)==len(h) or s!=min(tuple(s[(a+d*i)%8] for i in range(8))
                                    for a in range(8) for d in (-1,1)):continue
        x=tuple(3*q-n-s[i]-s[(i+3)%8]-s[(i+6)%8] for i in range(8))
        w=[a for a in range(8) for _ in range(x[a])]
        m=sum((a-b)%8 in (0,1,2,6,7) for a,b in combinations(w,2))
        if m<=sum(n-h for h in range(1,q)):P.append((s,x))
    return sorted(P,key=lambda y:(sum(v*v for v in y[0]),
        max(abs(8*sum(y[0][(i+j)%8] for j in range(k))-k*sum(y[0]))
            for i in range(8) for k in range(1,8)),y[0]))

def verify(w,q,x):
    w=list(map(int,w)); n=len(w)
    blue=lambda i,j:min((w[i]-w[j])%8,(w[j]-w[i])%8)<=2
    assert n==5*q//2 and tuple(w.count(i) for i in range(8))==x
    assert all(blue(i,j) or blue(i,k) or blue(j,k) for i,j,k in combinations(range(n),3))
    L=[[1]*n for _ in w]; R=[[1]*n for _ in w]
    for i in reversed(range(n)):
        for j in range(i+1,n):
            L[i][j]=max(L[i][j-1],1+R[i+1][j] if blue(i,j) else 1)
            R[i][j]=max(R[i+1][j],1+L[i][j-1] if blue(i,j) else 1)
    val=max(r[-1] for r in L)
    assert val<=q
    print("INDEPENDENT CERTIFICATE",n,val,"red triangles",0,flush=True)

with tempfile.TemporaryDirectory() as td:
    cc=shutil.which("g++") or shutil.which("clang++")
    if not cc:
        print("No C++ compiler; corner-counter search not run.")
    else:
        exe=os.path.join(td,"corner")
        subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],
                       input=src,text=True,check=True)
        P={q:profiles(q) for q in (6,8,10,12,16)}
        jobs=[(6,0,2000),(16,0,18000)]+[(8,i,2000) for i in range(4)]
        jobs += [(10,i,3500) for i in range(19)]
        jobs += [(12,i,1600) for i in range(81)]
        stats=Counter()
        for q,i,ms in jobs:
            s,x=P[q][i]
            r=subprocess.run([exe],input=" ".join(map(str,(q,ms,*x)))+"\n",
                             text=True,capture_output=True,check=True).stdout.strip()
            stats[q,r.split()[0]]+=1
            if q!=12 or i<10 or r.startswith("HIT"):
                print(q,i,"s="+''.join(map(str,s)),r,flush=True)
            if r.startswith("HIT"):
                verify(r.split(" word=")[1].split()[0],q,x)
                break
        print("SUMMARY",dict(stats))
```
