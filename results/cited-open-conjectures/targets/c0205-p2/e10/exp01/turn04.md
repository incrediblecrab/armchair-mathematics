```python
import itertools, shutil, subprocess, tempfile
from pathlib import Path
import networkx as nx

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int pc(int m){return __builtin_popcount((unsigned)m);}
int ix(int m){return __builtin_ctz((unsigned)m);}
mt19937 gen(741205);
int randn(int n){return gen()%n;}
int bitpick(int m){int k=randn(pc(m));while(k--)m&=m-1;return m&-m;}
using Eight=array<int,8>;
struct Half {
    int n,full; Eight f{},g{};
    int inc[256]{},fn[256]{},single[256]{};
    bool margins[256][5][5]{};
    void prep(int N,const Eight &F,const Eight &E,int mark){
        n=N;full=(1<<n)-1;f=F;
        for(int i=0;i<n;i++)g[i]=5+(i==mark)-pc(f[i]);
        for(int h=1;h<=full;h++){
            int i=ix(h),k=h&(h-1);
            inc[h]=inc[k]|E[i];fn[h]=fn[k]|f[i];
            for(int q=h;q;q&=q-1){
                int v=ix(q);
                for(int c=f[v]&~fn[h^(1<<v)];c;c&=c-1){
                    int j=ix(c),et=E[v];
                    for(int t=pc(f[v]&((1<<j)-1));t--;){et&=et-1;}
                    // E[v]'s incident edges are ordered by the opposite label.
                    single[h]|=et&-et;
                }
            }
        }
        int sums[256]={};
        for(int x=1;x<=full;x++)sums[x]=sums[x&(x-1)]+g[ix(x)];
        for(int h=1;h<=full;h++) for(int a=0;a<=4;a++)for(int b=0;b<=n-4;b++){
            if(!a&&!b)continue;
            bool ok=true;
            for(int x=1;x<=full&&ok;x++){
                int k=pc(x),j=pc(x&~h);
                ok=sums[x]<=a*min(3,j)+b*min(4,j)+(4-a)*min(3,k)+(n-4-b)*min(4,k);
            }
            margins[h][a][b]=ok;
        }
    }
};
struct Anchor{int h,j,t,u,b;};
struct Family{int id,mark;Half L,R;vector<Anchor> anchors;};
struct Data {
    int pen=0,alone=0,near=0;
    int count[16]{},tight[16][16]{};
};
Data data(const Half &s,const Eight &rows){
    Data d;
    int uni[256]={},lu[256]={};Eight cols{};
    for(int i=0;i<s.n;i++)
        for(int q=rows[i];q;q&=q-1)cols[ix(q)]|=1<<i;
    for(int h=1;h<=s.full;h++){
        int i=ix(h),k=h&(h-1);
        uni[h]=uni[k]|rows[i];lu[h]=lu[k]|cols[i];
        int delta=pc(uni[h])+pc(s.fn[h])-pc(h)-3;
        d.pen+=(delta<0)+(pc(uni[h])<pc(h));
        if(!delta)d.alone|=s.single[h];
        if(delta==1)d.near|=s.single[h];
        int diff=pc(lu[h])-pc(h>>4)-3;
        if(diff<0)d.pen++;
        if(!diff)d.tight[h&15][d.count[h&15]++]=s.inc[s.full^lu[h]];
    }
    return d;
}
struct Eval{int val,cov,both,pen;};
Eval evaluate(const Data &l,const Data &r){
    int pen=l.pen+r.pen,both=0;
    for(int p=0;p<16;p++)for(int i=0;i<l.count[p];i++)
        for(int j=0;j<r.count[15^p];j++){
            int e=l.tight[p][i]&r.tight[15^p][j];
            if(!e)pen++;
            else if(!(e&(e-1)))both|=e;
        }
    int cov=both|l.alone|r.alone;
    return {100*pc(cov)+3*pc((l.near|r.near)&~cov)-155*min(pen,20),cov,both,pen};
}
Eight allowed(const Half&s,int h,int selected){
    Eight a{};
    for(int i=0;i<s.n;i++)a[i]=s.full^((h>>i&1)?selected:0);
    return a;
}
Eight initialize(const Half&s,const Eight&a){
    // Integral augmentations in the capacitated bipartite network.
    int n=s.n,N=2*n+2,t=N-1,c[18][18]={};
    for(int i=0;i<n;i++){
        c[0][1+i]=s.g[i];c[1+n+i][t]=3+(i>=4);
        for(int j=0;j<n;j++)if(a[i]>>j&1)c[1+i][1+n+j]=1;
    }
    array<int,18> order; iota(order.begin(),order.end(),0);
    int flow=0;
    while(true){
        shuffle(order.begin(),order.begin()+N,gen);
        int q[18],par[18];fill(par,par+N,-1);q[0]=0;par[0]=0;
        int end=1;
        for(int z=0;z<end&&par[t]<0;z++){
            int v=q[z];
            for(int k=0;k<N;k++){
                int w=order[k];if(c[v][w]&&par[w]<0){par[w]=v;q[end++]=w;}
            }
        }
        if(par[t]<0)break;
        for(int v=t;v;v=par[v]){c[par[v]][v]--;c[v][par[v]]++;}
        flow++;
    }
    if(flow!=4*n-4)abort();
    Eight r{};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(c[1+n+j][1+i])r[i]|=1<<j;
    return r;
}
bool change(Eight &r,const Eight&a,int n){
    for(int z=0;z<12;z++){
        int i=randn(n),j=randn(n);
        int x=r[i]&~r[j]&a[j],y=r[j]&~r[i]&a[i];
        if(x&&y){
            int d=bitpick(x)|bitpick(y);r[i]^=d;r[j]^=d;return true;
        }
    }
    return false;
}
int main(){
    vector<vector<int>> ts={{3,6},{1,3,2},{7,4},{1,1,3},{15},{1,1,1,1}};
    // The transposed subdivided claw has rows 1,1,3.
    vector<array<int,3>> triples;
    for(int i=0;i<6;i++)for(int j=i;j<6;j++)for(int k=j;k<6;k++)
        if(ts[i].size()+ts[j].size()+ts[k].size()==7)triples.push_back({i,j,k});
    vector<Family> cases;
    for(int id=0;id<(int)triples.size();id++){
        Eight F{},G{},E{},Q{};int x=0,y=0,e=0;
        for(int code:triples[id]){
            for(int mask:ts[code]){
                F[x]=mask<<y;
                for(int z=F[x];z;z&=z-1){int c=ix(z);G[c]|=1<<x;E[x]|=1<<e;Q[c]|=1<<e;e++;}
                x++;
            }
            y+=5-ts[code].size();
        }
        for(int m=0;m<7;m++){
            cases.emplace_back();
            Family& f=cases.back();f.id=id;f.mark=m;
            f.L.prep(7,F,E,m);f.R.prep(8,G,Q,-1);
            for(int h=1;h<128;h++)for(int j=1;j<256;j++){
                if(pc(f.L.inc[h]&f.R.inc[j])!=1)continue;
                int u=4-pc(h),b=5-pc(j);
                if(u<0||u>3||b<0||b>4)continue;
                for(int t=0;t<=4;t++)
                    if(f.L.margins[h][t][u]&&f.R.margins[j][4-t][b])
                        f.anchors.push_back({h,j,t,u,b});
            }
        }
    }
    int best=-1,rest=0;long long moves=0;
    auto start=Clock::now();
    while(chrono::duration<double>(Clock::now()-start).count()<226){
        int id=randn(cases.size());
        if(randn(3)!=0){
            // Favor paths and branched paths: only those passed the most
            // stringent witnesses in the preceding exhaustive screen.
            while(triples[cases[id].id][2]>=4)id=randn(cases.size());
        }
        const Family &f=cases[id];if(f.anchors.empty())continue;
        Anchor w=f.anchors[randn(f.anchors.size())];
        int lt=(1<<w.t)-1, lu=((1<<w.u)-1)<<4, rb=((1<<w.b)-1)<<4;
        Eight a=allowed(f.L,w.h,lt|lu),b=allowed(f.R,w.j,(15^lt)|rb);
        Eight l=initialize(f.L,a),r=initialize(f.R,b);
        Data dl=data(f.L,l),dr=data(f.R,r);
        Eval cur=evaluate(dl,dr);
        int K=1100+randn(1500);
        for(int k=0;k<K;k++){
            if(!cur.pen&&cur.both&&pc(cur.cov)>best){
                best=pc(cur.cov);
                cout<<"BEST "<<best<<" "<<f.id<<" "<<f.mark;
                for(int i=0;i<7;i++)cout<<" "<<(f.L.f[i]|(l[i]<<8));
                for(int j=0;j<8;j++){
                    int mask=(j<4)?1<<(8+j):0;
                    for(int i=0;i<8;i++)if(r[i]>>j&1)mask|=1<<i;
                    cout<<" "<<mask;
                }
                cout<<endl;
                if(best==8){cout<<"RUN "<<rest<<" "<<moves<<endl;return 0;}
            }
            bool side=randn(2);Eight next=side?r:l;
            if(!change(next,side?b:a,side?8:7))continue;
            Data dd=data(side?f.R:f.L,next);
            Eval val=side?evaluate(dl,dd):evaluate(dd,dr);
            double temp=4+55.0*(K-k)/K;
            if(val.val>=cur.val||generate_canonical<double,30>(gen)<exp((val.val-cur.val)/temp)){
                cur=val;if(side){r=next;dr=dd;}else{l=next;dl=dd;}
            }
            moves++;
        }
        rest++;
    }
    cout<<"RUN "<<rest<<" "<<moves<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    source=Path(td)/'search.cpp'
    source.write_text(src)
    exe=Path(td)/'search'
    compiler=shutil.which('g++') or shutil.which('clang++')
    if not compiler:
        print("No native compiler; no additional search completed.")
        raise SystemExit
    subprocess.run([compiler,'-std=c++17','-O3','-march=native',str(source),'-o',str(exe)],
                   check=True)
    records=[]
    with subprocess.Popen([str(exe)],stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            print(line.rstrip(),flush=True)
            if line.startswith('BEST '):
                records.append(list(map(int,line.split()[1:])))
    assert proc.returncode==0
if records:
    score,typ,mark,*rows=records[-1]
    assert len(rows)==15
    H=nx.Graph()
    H.add_edges_from((i,15+j) for i in range(15) for j in range(15)
                     if (i<7)!=(j<8) and rows[i]>>j&1)
    M=nx.bipartite.maximum_matching(H,top_nodes=range(15))
    perm=[M[i]-15 for i in range(15)]
    D=nx.DiGraph()
    D.add_nodes_from(range(15))
    D.add_edges_from((i,v) for i in range(15) for v,c in enumerate(perm) if v!=i and rows[i]>>c&1)
    heavy={(u,v) for u,v in D.edges if D.out_degree(u)>3 and D.in_degree(v)>3}
    assert len(heavy)==12 and not any(D.out_degree(v)==D.in_degree(v)==3 for v in D)
    witnessed={}; mixed={}; checks=0
    for z in range(3):
        for S in itertools.combinations(range(15),z):
            G=D.copy(); G.remove_nodes_from(S)
            assert nx.is_strongly_connected(G)
            checks+=1
            for u,v in heavy:
                if not G.has_edge(u,v): continue
                G.remove_edge(u,v)
                L=nx.descendants(G,u)|{u}
                if v not in L:
                    R=set(G)-L
                    cut=(sorted(L),S,sorted(R))
                    witnessed[u,v]=cut
                    if any(i>=7 for i in L) and any(perm[i]>=8 for i in R):
                        mixed[u,v]=cut
                G.add_edge(u,v)
    assert checks==121 and len(witnessed)==score
    # The reachable-side cut need not be the only cut for that separator.
    N=[0]*32768
    for I in range(1,32768):
        b=I&-I
        N[I]=N[I^b]|rows[b.bit_length()-1]
    both=[]
    for I in range(128,32768):
        if I.bit_count()>12 or N[I].bit_count()!=I.bit_count()+3: continue
        for u,v in heavy:
            if I>>u&1 and not (N[I^(1<<u)]>>perm[v]&1):
                W=(32767^N[I])|(1<<perm[v])
                if W>>8: both.append((u,v,I,W))
    assert both
    print('VERIFIED',dict(score=score,row_masks=rows,column_matching=perm,checks=checks,
                          critical_heavy=sorted(witnessed),both_rectangle=both[0]),flush=True)
```
