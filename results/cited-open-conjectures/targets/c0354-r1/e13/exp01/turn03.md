```python
from pathlib import Path
import subprocess

d = Path("/tmp/iu21-ws3_xbl5")
assert (d/"profiles.i32").stat().st_size == 470680*32
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
struct Row { int id,m,w,flags,oc,ow,ac,aw; };
struct Query { short ix[2][12]{}; int n[2]{}; };
constexpr int N=21, MASK=(1<<N)-1, W=8, L=22*22;
struct alignas(32) Block { U b[W]{}; };
vector<Row> v;
vector<Query> q;
vector<int> residual,anchors,outs,packed;
vector<vector<Block>> pred;
vector<Block> live;
vector<int> pageOf,bitOf;
int remaining;
int rev(int m) {
    int r=0;
    for(int j=0;j<N;++j) r=r*2+((m>>j)&1);
    return r;
}
int key(int s,int j,int k){return s*L+22*j+k;}
void makeQuery(int i) {
    for(int s=0;s<2;++s) {
        int m=s?rev(MASK^v[i].m):v[i].m,h=0;
        for(int j=1;j<=N;++j) {
            h+=(m>>(j-1))&1;
            if(((m>>(j-1))&3)==1 && h>=2)
                q[i].ix[s][q[i].n[s]++]=key(s,j,j+1-h);
        }
    }
}
void rebuild(){
    packed.clear();
    for(int i:outs) if(residual[i]) packed.push_back(i);
    int pages=(packed.size()+W*64-1)/(W*64);
    pred.assign(2*L,vector<Block>(pages));
    live.assign(pages,{});
    for(int k=0;k<(int)packed.size();++k) {
        int i=packed[k], p=k/(64*W), word=k/64%W;
        U bit=U(1)<<(k%64);
        pageOf[i]=p;bitOf[i]=k%(64*W);
        live[p].b[word]|=bit;
        for(int s=0;s<2;++s) {
            int m=s?rev(MASK^v[i].m):v[i].m,h=0;
            for(int j=1;j<=N;++j) {
                h+=(m>>(j-1))&1;
                pred[key(s,j,h)][p].b[word]|=bit;
            }
        }
    }
    for(int s=0;s<2;++s) for(int j=1;j<=N;++j) for(int t=1;t<=j;++t) {
        auto &a=pred[key(s,j,t)],&b=pred[key(s,j,t-1)];
        for(int p=0;p<pages;++p) for(int k=0;k<W;++k) a[p].b[k]|=b[p].b[k];
    }
}
inline Block filter(Block b,int i,int p) {
    Block c=b;
    const Query &z=q[i];
    for(int s=0;s<2;++s) {
        Block &a=s?c:b;
        for(int k=0;k<z.n[s];++k) {
            const Block &t=pred[z.ix[s][k]][p];
            for(int j=0;j<W;++j) a.b[j]&=t.b[j];
        }
    }
    for(int j=0;j<W;++j) b.b[j]|=c.b[j];
    return b;
}
inline bool nonempty(const Block &a) {
    U u=0;
    for(U t:a.b) u|=t;
    return u!=0;
}
// Independent verification using the middle-walk formula and original IDs.
bool conflict(int i,int j) {
    int a=v[i].id,b=v[j].id,x=a/9,y=b/9,h=0,D=0;
    for(int t=0;t<17;++t) {
        h+=((x>>t)&1)+((y>>t)&1)-1;
        D=max(D,h);
    }
    return D<(a%9)/3+(b%9)/3 || D-h<a%3+b%3;
}
int main(int argc,char **argv){
    int seconds=argc>1?atoi(argv[1]):200;
    ifstream input("profiles.i32",ios::binary);
    Row r;
    while(input.read((char*)&r,sizeof(r))) v.push_back(r);
    assert(v.size()==470680);
    int nv=v.size();
    q.resize(nv);residual.resize(nv);pageOf.resize(nv);bitOf.resize(nv);
    for(int i=0;i<nv;++i) {
        makeQuery(i);
        residual[i]=v[i].w;
        ((v[i].flags&1)?anchors:outs).push_back(i);
    }
    sort(anchors.begin(),anchors.end(),[](int i,int j){
        auto f=[](int k){return make_tuple(v[k].ow,v[k].oc,v[k].id);};
        return f(i)<f(j);
    });
    sort(outs.begin(),outs.end(),[](int i,int j){
        auto f=[](int k){return make_tuple(!(v[k].flags&6),v[k].ow+v[k].aw,v[k].id);};
        return f(i)<f(j);
    });
    int start=0,groups=0,cost=0,pairs=0;
    ifstream st("state.bin",ios::binary);
    if(st) {
        int hdr[4];st.read((char*)hdr,sizeof(hdr));start=hdr[0];groups=hdr[1];cost=hdr[2];pairs=hdr[3];
        st.read((char*)residual.data(),4*nv);
        assert(st.good());
    }
    remaining=0; for(int i:outs) remaining+=residual[i]>0;
    rebuild();
    ofstream out("groups.bin",ios::binary|(start?ios::app:ios::trunc));
    vector<int> idx,group,record;
    vector<Block> cand;
    auto now=chrono::steady_clock::now;
    auto begin=now();
    int pos=start;
    for(;pos<(int)anchors.size();++pos) {
        if((pos-start)%256==0 && chrono::duration<double>(now()-begin).count()>seconds) break;
        int a=anchors[pos];
        if(remaining && 4LL*remaining<3LL*(int)packed.size()) rebuild();
        idx.clear();cand.clear();
        if(v[a].oc && remaining) {
            for(int p=0;p<(int)live.size();++p) {
                Block b=filter(live[p],a,p);
                if(nonempty(b)) {idx.push_back(p);cand.push_back(b);}
            }
        }
        while(residual[a]){
            group.clear();
            for(int l=0;l<(int)idx.size();++l) {
                int p=idx[l];
                Block b=cand[l];
                for(int t=0;t<W;++t) b.b[t]&=live[p].b[t];
                if(!nonempty(b)) continue;
                for(int other:group) {
                    b=filter(b,other,p);
                    if(!nonempty(b)) break;
                }
                for(int t=0;t<W;++t) while(b.b[t]) {
                    int k=__builtin_ctzll(b.b[t]);
                    int o=packed[(p*W+t)*64+k];
                    assert(residual[o]>0 && conflict(a,o));
                    for(int j:group) assert(conflict(j,o));
                    group.push_back(o);
                    b.b[t]&=b.b[t]-1;
                    b=filter(b,o,p);
                }
            }
            int c=residual[a];
            for(int j:group) c=min(c,residual[j]);
            record={c,(int)group.size()+1,v[a].id};
            residual[a]-=c;
            for(int j:group) {
                record.push_back(v[j].id);
                residual[j]-=c;
                if(!residual[j]) {
                    int k=bitOf[j]; live[pageOf[j]].b[k/64]&=~(U(1)<<(k%64));
                    --remaining;
                }
            }
            int g=group.size();
            pairs+=g*(g+1)/2;
            out.write((char*)record.data(),4*record.size());
            ++groups;cost+=c;
        }
    }
    out.close();assert(out.good());
    int hdr[]={pos,groups,cost,pairs};
    ofstream save("state.bin",ios::binary|ios::trunc);
    save.write((char*)hdr,sizeof(hdr));save.write((char*)residual.data(),4*nv);
    save.close();assert(save.good());
    int gap=0,runnergap=0;
    for(int i:outs){gap+=residual[i];if(v[i].flags&6)runnergap+=residual[i];}
    cout<<"anchors processed "<<pos<<"/"<<anchors.size()<<"; groups "<<groups
        <<"; checked conflict pairs "<<pairs<<"; cost "<<cost
        <<"; residual outsider profiles/weight/runner weight "<<remaining<<"/"<<gap<<"/"<<runnergap
        <<"; seconds "<<chrono::duration<double>(now()-begin).count()<<endl;
}
'''
(d/"cover.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","cover.cpp","-o","cover"],cwd=d,check=True)
subprocess.run(["./cover","220"],cwd=d,check=True)
```
