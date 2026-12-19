```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time
from itertools import combinations

# Use a certificate that tests all realizable U for an outer face simultaneously.
# S covers the parent vertices, no two S-edges share a face, and S avoids the
# outer triangle. For U retain precisely the S-edges with an endpoint in U.
# Flip the retained edges to the opposite diagonals (parallel edges are OK).
# Every required rainbow face survives. Each u in U has three open neighbors
# forming a triangle after the flips. Thus a proper coloring of the auxiliary
# planar graph is a witness, not a properness restriction on the original map.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
using namespace std;
using B=uint8_t; using V=uint32_t; using E=uint64_t;
constexpr int K=19;
V b(int v){return V(1)<<v;} E ebit(int e){return E(1)<<e;}
int lo(V m){return __builtin_ctz(m);} int le(E m){return __builtin_ctzll(m);}
int pop(V m){return __builtin_popcount(m);} int pec(E m){return __builtin_popcountll(m);}
struct G{
    int n=0; B d[K]{},a[K][K]{}; V nb[K]{};
    void add(int v,int w){a[v][d[v]++]=w;nb[v]|=b(w);}
    bool load(istream& f,int m){
        string s(7*m-12,0);
        if(!f.read(s.data(),s.size())){assert(f.gcount()==0);return false;}
        *this=G{};n=m;int j=0;
        for(int v=0;v<n;v++){int k=B(s[j++]);while(k--)add(v,B(s[j++]));}
        assert(j==(int)s.size());return true;
    }
    void check()const{
        int sum=0;
        for(int v=0;v<n;v++){
            assert(d[v]>=4 && pop(nb[v])==d[v] && !(nb[v]&b(v)));
            sum+=d[v];
            for(int j=0;j<d[v];j++){
                int w=a[v][j],z=a[v][(j+1)%d[v]],k=0;
                while(k<d[w] && a[w][k]!=z)k++;
                assert(k<d[w] && a[w][(k+1)%d[w]]==v && pop(nb[v]&nb[w])==2);
            }
        }
        assert(sum==6*n-12);
    }
};
G split(const G& p,int v,int i,int j){
    G g=p;int t=g.n++,a=p.a[v][i],b0=p.a[v][j],d=p.d[v];
    g.d[v]=0;g.nb[v]=0;
    for(int k=i;k<=j;k++)g.add(v,p.a[v][k]);g.add(v,t);
    for(int k=j;;k=(k+1)%d){g.add(t,p.a[v][k]);if(k==i)break;}g.add(t,v);
    for(int k=j;;k=(k+1)%d){
        int w=p.a[v][k],l=0;while(g.a[w][l]!=v)l++;
        if(w==a||w==b0){
            if(w==a)l++;
            for(int h=g.d[w];h>l;h--)g.a[w][h]=g.a[w][h-1];
            g.a[w][l]=t;g.d[w]++;g.nb[w]|=b(t);
        }else{g.a[w][l]=t;g.nb[w]^=b(v)|b(t);}
        if(k==i)break;
    }
    return g;
}
int rankedge(const G& g,int v,int w){return 32*min(g.d[v],g.d[w])+max(g.d[v],g.d[w]);}
bool reducible(const G& g,int v,int w){
    V a=g.nb[v]&~g.nb[w]&~b(w),c=g.nb[w]&~g.nb[v]&~b(v);
    while(a){if(g.nb[lo(a)]&c)return false;a&=a-1;}return true;
}
bool eligible(const G& g,int v,int w){
    int r=rankedge(g,v,w);if(r==132)return true;
    for(int x=0;x<g.n;x++)if(32*g.d[x]+4<r)
        for(int j=0;j<g.d[x];j++){
            int y=g.a[x][j];if(g.d[y]<g.d[x]||(g.d[y]==g.d[x]&&y<x))continue;
            if(rankedge(g,x,y)<r && reducible(g,x,y))return false;
        }
    return true;
}
string canon(const G& g){
    struct Flag{int v,j,t;};Flag fl[12*K];int nf=0;
    unsigned best=0;int md=*min_element(g.d,g.d+g.n);
    for(int v=0;v<g.n;v++)if(g.d[v]==md)
        for(int j=0;j<md;j++)for(int t:{1,-1}){
            auto d=[&](int k){return unsigned(g.d[g.a[v][(j+t*k+md)%md]]);};
            unsigned s=(d(0)<<20)|(d(1)<<15)|(d(-1)<<10)|(d(2)<<5)|d(-2);
            if(s>best){nf=0;best=s;}if(s==best)fl[nf++]={v,j,t};
        }
    string out;
    for(int h=0;h<nf;h++){
        auto [v,j,t]=fl[h];B id[K]{},q[K],par[K],s[7*K];int len=0,nq=1;
        id[v]=1;q[0]=v;
        for(int i=0;i<nq;i++){
            int z=q[i],d=g.d[z],k=0;
            if(!i)k=j;else while(g.a[z][k]!=par[i])k++;
            s[len++]=d;
            for(int l=0;l<d;l++){
                int w=g.a[z][k];
                if(!id[w]){par[nq]=z;q[nq++]=w;id[w]=nq;}
                s[len++]=id[w]-1;k+=t;if(k==d)k=0;if(k<0)k=d-1;
            }
        }
        assert(nq==g.n && len==7*g.n-12);
        if(out.empty()||char_traits<char>::compare((char*)s,out.data(),len)<0)
            out.assign((char*)s,len);
    }
    return out;
}
string fn(int n){return to_string(n)+".bin";}
void gen(int n){
    if(n==6){
        G g;g.n=6;
        for(int i=0;i<4;i++){for(int x:{4,(i+3)%4,5,(i+1)%4})g.add(i,x);g.add(4,i);g.add(5,3-i);}
        g.check();ofstream(fn(6),ios::binary)<<canon(g);return;
    }
    ifstream in(fn(n-1),ios::binary);assert(in);
    ofstream out(fn(n),ios::binary);assert(out);
    unordered_set<string> seen;G p;
    while(p.load(in,n-1))
        for(int v=0;v<p.n;v++)for(int i=0;i<p.d[v];i++)
            for(int j=i+2;j<p.d[v]&&j-i<=p.d[v]-2;j++){
                G g=split(p,v,i,j);
                if(!eligible(g,v,n-1))continue;
                string s=canon(g);if(seen.insert(s).second)out<<s;
            }
    assert(out.good());
}
struct Cert{
    int ne=0,t=0,id[K][K]{};V all,faces,ends[48]{},ef[48]{},fv[32]{};
    E stars[K]{},fe[32]{},ban[48]{},edges,safe,answer;
    Cert(const G& g){
        all=b(g.n)-1;
        for(int v=0;v<g.n;v++)for(int j=0;j<g.d[v];j++){
            int w=g.a[v][j];if(v>=w)continue;
            int k=ne++;id[v][w]=id[w][v]=k;ends[k]=b(v)|b(w);
            stars[v]|=ebit(k);stars[w]|=ebit(k);
        }
        edges=ebit(ne)-1;
        for(int v=0;v<g.n;v++)for(int j=0;j<g.d[v];j++){
            int w=g.a[v][j],z=g.a[v][(j+1)%g.d[v]];
            if(min(w,z)<=v)continue;
            fv[t]=b(v)|b(w)|b(z);
            for(int k:{id[v][w],id[w][z],id[z][v]}){fe[t]|=ebit(k);ef[k]|=b(t);}
            t++;
        }
        assert(t==2*g.n-4 && ne==3*g.n-6);faces=~V(0)>>(32-t);
        for(int k=0;k<ne;k++){
            assert(pop(ef[k])==2);
            V m=ef[k];int i=lo(m),j=lo(m&(m-1));ban[k]=fe[i]|fe[j];
            assert(pec(ban[k])==5 && (fv[i]&fv[j])==ends[k]);
            int v=lo(ends[k]),w=lo(ends[k]&(ends[k]-1));
            V opp=fv[i]^fv[j];assert(pop(opp)==2 && opp==(g.nb[v]&g.nb[w]));
            // The two untouched sides of either incident face give the two
            // old edges of the neighbor triangle at either end of this flip.
            for(V q=opp;q;q&=q-1)for(int x:{v,w})
                assert(ban[k]&ebit(id[x][lo(q)]));
        }
    }
    bool find(V u,E free,E used){
        if(!u){answer=used;return true;}
        E opts=0;int mn=99;
        for(V m=u;m;m&=m-1){
            E a=stars[lo(m)]&free;int k=pec(a);
            if(!k)return false;if(k<mn){mn=k;opts=a;}
        }
        E preferred=0;
        for(E m=opts;m;m&=m-1)if(!(ends[le(m)]&~u))preferred|=m&-m;
        E first=opts&safe, groups[]={first&preferred,first&~preferred,
                                      opts&~safe&preferred,opts&~safe&~preferred};
        for(E group:groups)for(E m=group;m;m&=m-1){
            int k=le(m);
            if(find(u&~ends[k],free&~ban[k],used|ebit(k)))return true;
        }
        return false;
    }
    V verify(E s){
        V hit=0,covered=0;
        for(;s;s&=s-1){
            int k=le(s);assert(!(hit&ef[k]));hit|=ef[k];covered|=ends[k];
        }
        assert(covered==all);return faces&~hit;
    }
};
void run(int n){
    long long num=0,sol=0,miss=0,failed=0,covered=0;
    int maxsets=0;array<long long,33> hist{};G g,sample;
    E sampleS=0;V sampleF=0;
    ifstream in(fn(n),ios::binary);assert(in);
    while(g.load(in,n)){
        num++;g.check();Cert c(g);V todo=c.faces;
        int sets=0;bool bad=false;E first=0;V ff=0;
        while(todo){
            int f=lo(todo);c.safe=0;
            for(int k=0;k<c.ne;k++)if(!(c.ef[k]&todo))c.safe|=ebit(k);
            if(!c.find(c.all,c.edges&~c.fe[f],0)){
                if(miss<3){
                    cout<<"STRUCTURAL MISS n="<<n<<" index="<<num-1<<" outer="<<c.fv[f]<<endl;
                }
                bad=true;miss++;todo^=b(f);continue;
            }
            V good=c.verify(c.answer);assert(good&b(f));
            if(!sets){first=c.answer;ff=c.fv[f];}
            covered+=pop(good&todo);todo&=~good;sets++;
        }
        hist[sets]++;sol+=sets;failed+=bad;
        if(sets>maxsets){maxsets=sets;sample=g;sampleS=first;sampleF=ff;}
    }
    assert(num==(n==16?30926:n==17?158428:836749));
    assert(covered+miss==num*(2*n-4));
    cout<<"RESULT "<<n<<" parents "<<num<<" certified_outers "<<covered
        <<" structural_misses "<<miss<<" affected_parents "<<failed
        <<" certificates "<<sol<<" maximum_per_parent "<<maxsets<<" histogram";
    for(int i=0;i<=maxsets;i++)if(hist[i])cout<<" "<<i<<":"<<hist[i];
    cout<<endl;
    if(sampleS){
        Cert c(sample);cout<<"SAMPLE "<<n<<" "<<sampleF<<" "<<c.t;
        for(int i=0;i<c.t;i++)cout<<" "<<c.fv[i];
        cout<<" "<<pec(sampleS);
        for(E m=sampleS;m;m&=m-1)cout<<" "<<c.ends[le(m)];
        cout<<endl;
    }
}
int main(){
    for(int n=6;n<=18;n++){gen(n);if(n>=16)run(n);}
}
'''
with TemporaryDirectory(prefix="patchflip_") as tmp:
    w=Path(tmp)
    (w/"cert.cpp").write_text(src)
    subprocess.run(["g++","-O3","-mpopcnt","-std=c++17","cert.cpp","-o","cert"],cwd=w,check=True)
    t0=time.monotonic()
    proc=subprocess.Popen(["./cert"],cwd=w,text=True,stdout=subprocess.PIPE)
    for line in proc.stdout:
        if not line.startswith("SAMPLE "):
            print(line.strip(),"elapsed",round(time.monotonic()-t0,2),flush=True)
            continue
        data=list(map(int,line.split()[1:]))
        n,outer,t=data[:3]
        faces=data[3:3+t]
        size=data[3+t]
        S=data[4+t:]
        assert len(S)==size
        def verts(m): return [v for v in range(n) if (m>>v)&1]
        marks=[f for f in faces if not f&outer]
        touched=0
        for f in marks: touched|=f
        U=((1<<n)-1)^touched
        assert outer&U==outer and marks and marks==[f for f in faces if f!=outer and not f&U]
        adj=[set() for _ in range(n)]
        for f in faces:
            for a,b0 in combinations(verts(f),2):
                adj[a].add(b0);adj[b0].add(a)
        aux=[s.copy() for s in adj]
        for edge in S:
            if edge&U:
                a,b0=verts(edge)
                x,y=sorted(adj[a]&adj[b0])
                aux[a].remove(b0);aux[b0].remove(a)
                aux[x].add(y);aux[y].add(x)
        col=[-1]*n
        for h,v in enumerate(verts(outer)): col[v]=h
        def paint():
            left=[v for v in range(n) if col[v]<0]
            if not left: return True
            opts={v:set(range(4))-{col[x] for x in aux[v]} for v in left}
            v=min(left,key=lambda z:(len(opts[z]),-len(aux[z]),z))
            for h in sorted(opts[v]):
                col[v]=h
                if paint(): return True
            col[v]=-1
            return False
        assert paint()
        assert all(col[v]!=col[z] for v in range(n) for z in aux[v])
        assert all(len({col[z] for z in adj[v]})>=3 for v in verts(U))
        core="".join(map(str,col))
        for f in marks:
            tri=verts(f);q=len(col)
            missing=set(range(4))-{col[v] for v in tri}
            assert len(missing)==1
            col.append(missing.pop());adj.append(set(tri))
            for v in tri: adj[v].add(q)
        seen=[len({col[z] for z in s}) for s in adj]
        assert all(k>=min(3,len(s)) for k,s in zip(seen,adj))
        print("EXPLICIT n",n,"parent_faces",faces,"edge_cover",S,
              "outer",outer,"untouched",verts(U),"marks",len(marks),
              "core_colors",core,"open_neighborhood_histogram",
              {k:seen.count(k) for k in sorted(set(seen))},flush=True)
    assert proc.wait()==0
```
