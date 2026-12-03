```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

job = Path(tempfile.mkdtemp(prefix="p6-order15-", dir=".")).resolve()
print("Checkpoint directory:", job, flush=True)
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;

using G = array<uint16_t,15>;
using Counts = array<uint64_t,3>;
static_assert(sizeof(G)==30);
int pc(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
int bit(int i){return 1<<i;}
struct Hash {
    size_t operator()(const G& a) const {
        uint64_t h=1469598103934665603ULL;
        for(auto x:a) h=(h^x)*1099511628211ULL;
        return h;
    }
};
using Set=unordered_set<G,Hash>;

int reach(const G& a,int s,int domain){
    int seen=s;
    while(s){
        int v=ix(s); s&=s-1;
        int fresh=a[v]&domain&~seen;
        seen|=fresh; s|=fresh;
    }
    return seen;
}

// blocked is the union of closed neighborhoods of earlier path vertices,
// excluding the current tail from the list of vertices contributing a neighborhood.
struct Filter {
    const G& a; int n,full; bool entrance; vector<int>& cand;
    void walk(int first,int tail,int path,int blocked,int len){
        if(cand.empty()) return;
        int nextblocked=blocked|a[tail]|bit(tail);
        if(len>=3 && first<tail){
            int anti=full&~nextblocked, ends=bit(first)|bit(tail);
            if(len==3){
                int comps[8], nc=0;
                for(int s=anti;s;){
                    int c=reach(a,s&-s,s); s^=c;
                    if(c&(c-1)) comps[nc++]=c;
                }
                if(nc) cand.erase(remove_if(cand.begin(),cand.end(),[&](int t){
                    int x=t&path;
                    if(!x || (x&(x-1)) || !(x&ends)) return false;
                    for(int i=0;i<nc;i++)
                        if((t&comps[i]) && (comps[i]&~t)) return true;
                    return false;
                }),cand.end());
            }else if(len==5 || entrance || anti){
                cand.erase(remove_if(cand.begin(),cand.end(),[&](int t){
                    int x=t&path;
                    return x && !(x&(x-1)) && (x&ends) &&
                           (len==5 || entrance || (t&anti));
                }),cand.end());
            }
        }
        if(len<5) for(int s=a[tail]&~blocked&~path;s && !cand.empty();s&=s-1){
            int b=s&-s;
            walk(first,ix(b),path|b,nextblocked,len+1);
        }
    }
    void run(){
        for(int i=0;i<n && !cand.empty();i++) walk(i,i,bit(i),0,1);
    }
};
void pathcheck(){
    int bad=0;
    for(int e=0;e<1024;e++){
        G a{}; int k=0;
        for(int i=0;i<5;i++) for(int j=0;j<i;j++,k++)
            if(e&bit(k)){a[i]|=bit(j);a[j]|=bit(i);}
        vector<int> t;
        for(int s=0;s<32;s++) t.push_back(s);
        Filter{a,5,31,false,t}.run();
        for(int s=0;s<32;s++){
            G b=a; b[5]=s;
            for(int i=0;i<5;i++) if(s&bit(i)) b[i]|=32;
            int one=0,two=0;
            for(int i=0;i<6;i++){one+=pc(b[i])==1;two+=pc(b[i])==2;}
            bool p=(one==2 && two==4 && reach(b,1,63)==63);
            assert(p!=binary_search(t.begin(),t.end(),s));
            bad+=p;
        }
    }
    assert(bad==360);
}

// Exact individualization/refinement. Only transpositions of actual twins
// are suppressed; no hash or refinement signature decides isomorphism.
struct Part{int k=0; array<int,15> c{};};
struct Canon {
    const G& a; int n; G best;
    bool twins(int i,int j){return !((a[i]^a[j])&~(bit(i)|bit(j)));}
    void visit(Part p){
        while(p.k<n){
            Part old=p;
            for(int h=0;h<old.k && p.k<n;h++){
                Part q;
                for(int j=0;j<p.k;j++){
                    int m=p.c[j];
                    if(!(m&(m-1))){q.c[q.k++]=m;continue;}
                    int bins[16]={},used=0;
                    for(int s=m;s;s&=s-1){
                        int d=pc(a[ix(s)]&old.c[h]);
                        bins[d]|=s&-s; used|=bit(d);
                    }
                    for(;used;used&=used-1) q.c[q.k++]=bins[ix(used)];
                }
                p=q;
            }
            if(p.k==old.k) break;
        }
        int target=-1,small=16;
        for(int j=0;j<p.k;j++){
            int m=p.c[j],sz=pc(m);
            if(sz<2 || sz>=small) continue;
            for(int s=m&(m-1);s;s&=s-1)
                if(!twins(ix(m),ix(s))){target=j;small=sz;break;}
        }
        if(target<0){
            int pos[15],lab[15],k=0; G key{};
            for(int j=0;j<p.k;j++) for(int s=p.c[j];s;s&=s-1){
                lab[k]=ix(s);pos[ix(s)]=k++;
            }
            for(int i=0;i<n;i++)
                for(int s=a[lab[i]];s;s&=s-1) key[i]|=bit(pos[ix(s)]);
            if(key<best) best=key;
            return;
        }
        int tried=0;
        for(int s=p.c[target];s;s&=s-1){
            int v=ix(s);bool skip=false;
            for(int u=tried;u;u&=u-1) if(twins(v,ix(u))){skip=true;break;}
            if(skip) continue;
            tried|=bit(v);Part q;
            for(int j=0;j<p.k;j++){
                if(j==target){q.c[q.k++]=bit(v);q.c[q.k++]=p.c[j]^bit(v);}
                else q.c[q.k++]=p.c[j];
            }
            visit(q);
        }
    }
    G run(){
        best.fill(65535); Part p;p.c[p.k++]=bit(n)-1;visit(p);return best;
    }
};

void extend(const G& a,int n,Set& out,Counts& cnt){
    int full=bit(n)-1,available=0,noncut=0;
    for(int i=0;i<n;i++){
        if(pc(a[i])<5) available|=bit(i);
        int rem=full^bit(i);
        if(!rem || reach(a,rem&-rem,rem)==rem) noncut|=bit(i);
    }
    vector<int> cand;
    for(int t=available;t;t=(t-1)&available) if(pc(t)<=5) cand.push_back(t);
    cnt[0]+=cand.size();
    Filter{a,n,full,false,cand}.run();
    cnt[1]+=cand.size();
    for(int t:cand){
        G b=a;b[n]=t;
        for(int s=t;s;s&=s-1) b[ix(s)]|=bit(n);
        auto score=[&](int v){
            int d=32*pc(b[v]);
            for(int s=b[v];s;s&=s-1) d+=pc(b[ix(s)]);
            return d;
        };
        // A minimum-score noncut vertex can always be used as the new
        // vertex. Every vertex tested below is still noncut in the child.
        int competitors=noncut;
        if(!(t&(t-1))) competitors&=~t;
        int z=score(n);bool keep=true;
        for(int s=competitors;s;s&=s-1)
            if(score(ix(s))<z){keep=false;break;}
        if(!keep) continue;
        cnt[2]++;
        out.insert(Canon{b,n+1,{}}.run());
    }
}

bool win2(const int *a,int n,int h){
    // Robber vertices are 0,...,h-1. Both mobile cops can use all n.
    int c[17],rm=bit(h)-1,w[17][17],d[17][17],b[17][17];
    for(int i=0;i<n;i++) c[i]=a[i]|bit(i);
    for(int i=0;i<n;i++) for(int j=0;j<n;j++){
        w[i][j]=rm&~(c[i]|c[j]);
        if(!w[i][j]) return true;
    }
    int lo[256]={},hi[256]={};
    for(int s=1;s<bit(min(8,h));s++) lo[s]=lo[s&(s-1)]|(c[ix(s)]&rm);
    for(int s=1;s<bit(max(0,h-8));s++) hi[s]=hi[s&(s-1)]|(c[8+ix(s)]&rm);
    for(;;){
        for(int i=0;i<n;i++) for(int j=0;j<n;j++){
            int s=w[i][j];d[i][j]=lo[s&255]|hi[s>>8];
        }
        for(int i=0;i<n;i++) for(int j=0;j<n;j++){
            int v=rm;
            for(int s=c[i];s && v;s&=s-1) v&=d[ix(s)][j];
            if(!v) return true;
            b[i][j]=v;
        }
        bool changed=false;
        for(int i=0;i<n;i++) for(int j=0;j<n;j++){
            int v=w[i][j];
            for(int s=c[j];s && v;s&=s-1) v&=b[i][ix(s)];
            if(!v) return true;
            changed|=v!=w[i][j]; w[i][j]=v;
        }
        if(!changed) return false;
    }
}
void gamecheck(){
    int a[17]={},pairs[10],k=0;
    for(int s=0;s<32;s++) if(pc(s)==2) pairs[k++]=s;
    for(int i=0;i<10;i++) for(int j=0;j<10;j++)
        if(!(pairs[i]&pairs[j])) a[i]|=bit(j);
    assert(!win2(a,10,10));
    for(int i=0;i<5;i++) a[i]=bit((i+1)%5)|bit((i+4)%5);
    assert(win2(a,5,5));
}

bool load(const string& f,vector<G>& v,Counts& c){
    ifstream in(f,ios::binary);
    if(!in) return false;
    uint64_t n=0;
    in.read((char*)c.data(),sizeof(c));in.read((char*)&n,sizeof(n));
    if(!in) throw runtime_error("truncated header: "+f);
    v.resize(n);
    if(n) in.read((char*)v.data(),n*sizeof(G));
    if(!in || in.peek()!=EOF) throw runtime_error("invalid records: "+f);
    return true;
}
void save(const string& f,const vector<G>& v,const Counts& c){
    string tmp=f+".tmp";ofstream out(tmp,ios::binary|ios::trunc);
    uint64_t n=v.size();out.write((const char*)c.data(),sizeof(c));
    out.write((const char*)&n,sizeof(n));
    if(n) out.write((const char*)v.data(),n*sizeof(G));
    out.close();
    if(!out || rename(tmp.c_str(),f.c_str())) throw runtime_error("write failed: "+f);
}

int main(){
    pathcheck();gamecheck();
    cout<<"Local filter: all 32768 labeled six-vertex graphs agree; 360 induced paths."<<endl;
    vector<G> layer(1,G{});
    for(int n=1;n<15;n++){
        string f="order-"+to_string(n+1);Counts total{};
        vector<G> next;
        if(!load(f,next,total)){
            Set all;
            for(size_t i=0;i<layer.size();i+=1024){
                string part=f+"-part-"+to_string(i);
                vector<G> rows;Counts c{};
                if(!load(part,rows,c)){
                    Set chunk;
                    for(size_t j=i;j<min(i+1024,layer.size());j++) extend(layer[j],n,chunk,c);
                    rows.assign(chunk.begin(),chunk.end());save(part,rows,c);
                }
                for(int k=0;k<3;k++) total[k]+=c[k];
                all.insert(rows.begin(),rows.end());
                if(i && !(i%32768))
                    cout<<"order "<<n+1<<" parents through "<<min(i+1024,layer.size())
                        <<"/"<<layer.size()<<endl;
            }
            next.assign(all.begin(),all.end());sort(next.begin(),next.end());
            save(f,next,total);
        }
        layer.swap(next);
        if(n+1<=6){int expected[]={0,1,1,2,6,21,111};assert(layer.size()==size_t(expected[n+1]));}
        cout<<"order "<<n+1<<" distinct "<<layer.size()<<" cap-valid augmentations "<<total[0]
            <<" P6-free "<<total[1]<<" sent to canon "<<total[2]<<endl;
        if(n+1<14) continue;
        int h=n+1;vector<G> hard;Counts unused{};
        string hf="resistant-"+to_string(h);
        if(!load(hf,hard,unused)){
            for(const G& x:layer){
                int a[17]={};copy_n(x.begin(),h,a);
                if(!win2(a,h,h)) hard.push_back(x);
            }
            save(hf,hard,unused);
        }
        cout<<"order "<<h<<" resistant to two cops "<<hard.size()<<" of "<<layer.size()<<endl;
        if(h!=15) continue;
        ofstream live("live-footprints.txt");uint64_t legal=0,left=0,withLegal=0,withLeft=0;
        for(const G& x:hard){
            vector<int> t;
            for(int s=1;s<bit(h);s++) if(pc(s)<=6) t.push_back(s);
            Filter{x,h,bit(h)-1,true,t}.run();
            legal+=t.size();withLegal+=!t.empty();
            vector<int> survive;
            for(int s:t){
                int a[17]={};copy_n(x.begin(),h,a);
                a[15]=s|bit(16);a[16]=bit(15);
                for(int q=s;q;q&=q-1) a[ix(q)]|=bit(15);
                if(!win2(a,17,15)) survive.push_back(s);
            }
            if(!survive.empty()){
                left+=survive.size();withLeft++;
                for(auto row:x) live<<row<<" ";
                live<<":";
                for(int s:survive) live<<" "<<s;
                live<<"\n";
            }
        }
        live.close();if(!live) throw runtime_error("footprint write failed");
        cout<<"legal (H,T) "<<legal<<" on "<<withLegal<<" residuals; "
            <<"resistant with g fixed "<<left<<" on "<<withLeft<<" residuals"<<endl;
        cout<<(left?"Seven-entrance assembly required.":"No seven-entrance completion with a nonempty footprint can evade three cops.")<<endl;
    }
}
"""
cc = next((p for name in ("c++", "g++", "clang++") if (p := shutil.which(name))), None)
if cc is None:
    print("No native C++ compiler; catalog generation did not run.")
else:
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", "search"],
                   input=src, text=True, cwd=job, check=True)
    try:
        subprocess.run(["./search"], cwd=job, timeout=265, check=True)
    except subprocess.TimeoutExpired:
        print("Time slice ended. Completed batches are persistent; resume ./search in", job)
```
