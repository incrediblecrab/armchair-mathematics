```python
from pathlib import Path
import subprocess, sys, time, shutil

d = Path("p8c4_five_6bbx64_k").resolve()
assert (d/"search.py").is_file()
start = time.monotonic()
(d/"rup.cpp").write_text(r'''
#include <algorithm>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

void need(bool b, const string& msg) { if (!b) throw runtime_error(msg); }

struct Checker {
    int n;
    vector<signed char> a;
    vector<int> trail;
    vector<vector<int>> clauses, watches;
    unordered_multimap<uint64_t,int> ids;
    bool rootbad = false;
    explicit Checker(int n): n(n), a(n+1,0), watches(2*n+2) {}
    int ix(int l) const { return 2*abs(l)+(l<0); }
    int val(int l) const { return l>0 ? a[l] : -a[-l]; }
    bool put(int l) {
        if (val(l)) return val(l)>0;
        a[abs(l)] = l>0 ? 1 : -1;
        trail.push_back(l);
        return true;
    }
    bool propagate(size_t head) {
        while (head<trail.size()) {
            int f = -trail[head++];
            auto& w = watches[ix(f)];
            for (size_t i=0; i<w.size();) {
                int id = w[i];
                auto& c = clauses[id];
                if (c.empty()) { w[i]=w.back(); w.pop_back(); continue; }
                if (c[0]==f) swap(c[0],c[1]);
                need(c[1]==f,"watch invariant");
                if (val(c[0])>0) { ++i; continue; }
                size_t k=2;
                while (k<c.size() && val(c[k])<0) ++k;
                if (k<c.size()) {
                    swap(c[1],c[k]);
                    watches[ix(c[1])].push_back(id);
                    w[i]=w.back(); w.pop_back();
                } else {
                    if (!put(c[0])) return false;
                    ++i;
                }
            }
        }
        return true;
    }
    uint64_t key(const vector<int>& c) {
        uint64_t h=0;
        for (int l:c) {
            uint64_t x=ix(l)+UINT64_C(0x9e3779b97f4a7c15);
            x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
            x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
            h+=x^(x>>31);
        }
        return h;
    }
    void drop(const vector<int>& c) {
        auto r=ids.equal_range(key(c));
        for(auto it=r.first;it!=r.second;++it) {
            auto& old=clauses[it->second];
            if(old.size()==c.size() && is_permutation(old.begin(),old.end(),c.begin())) {
                vector<int>().swap(old); ids.erase(it); return;
            }
        }
        // Unstored clauses were already satisfied by permanent root consequences.
    }
    void add(vector<int> c) {
        if(rootbad) return;
        size_t k=0;
        for(size_t j=0;j<c.size();++j) {
            if(val(c[j])>0) return;
            if(val(c[j])==0) { swap(c[j],c[k]); ++k; }
        }
        if(!k) {rootbad=true; return;}
        if(k==1) {
            size_t h=trail.size();
            int u=c[0];
            rootbad=!put(u) || !propagate(h);
            return;
        }
        int id=clauses.size();
        ids.emplace(key(c),id);
        watches[ix(c[0])].push_back(id);
        watches[ix(c[1])].push_back(id);
        clauses.push_back(move(c));
    }
    bool rup(const vector<int>& c) {
        if (rootbad) return true;
        size_t h=trail.size();
        bool consistent=true;
        for(int l:c) if(!put(-l)) {consistent=false; break;}
        if(consistent) consistent=propagate(h);
        while(trail.size()>h) {a[abs(trail.back())]=0; trail.pop_back();}
        return !consistent;
    }
    vector<int> parse(const char* p) {
        vector<int> c;
        for(;;) {
            while(isspace(static_cast<unsigned char>(*p))) ++p;
            char* e=nullptr;
            long l=strtol(p,&e,10);
            need(e!=p,"unterminated clause");
            p=e;
            if(!l) break;
            need(l>=-n && l<=n,"literal out of range");
            c.push_back(int(l));
        }
        while(isspace(static_cast<unsigned char>(*p))) ++p;
        need(!*p,"trailing input");
        sort(c.begin(),c.end());
        c.erase(unique(c.begin(),c.end()),c.end());
        return c;
    }
};

int main(int argc,char** argv) {
    need(argc==3,"expected CNF and proof");
    ifstream f(argv[1]), p(argv[2]);
    string line,tag,fmt;
    need(bool(getline(f,line)),"missing header");
    int n=0,m=0;
    istringstream h(line); h>>tag>>fmt>>n>>m;
    need(tag=="p" && fmt=="cnf" && n>0 && m>0,"invalid header");
    Checker ck(n);
    int orig=0;
    while(getline(f,line)) {
        if(line.empty() || line[0]=='c') continue;
        ck.add(ck.parse(line.c_str())); ++orig;
    }
    need(orig==m,"incorrect input clause count");
    long long pos=0,adds=0,dels=0;
    bool empty=false;
    while(getline(p,line)) {
        ++pos;
        if(line.empty() || line[0]=='c') continue;
        bool del=line[0]=='d';
        auto c=ck.parse(line.c_str()+del);
        if(del) {ck.drop(c); ++dels; continue;}
        need(!empty,"addition after empty clause");
        if(!ck.rup(c)) {
            cerr<<"RUP failure at line "<<pos<<"\n"; return 2;
        }
        empty=c.empty(); ++adds;
        ck.add(move(c));
    }
    need(empty,"missing proved empty clause");
    cout<<"VERIFIED RUP additions="<<adds<<" deletions="<<dels<<" input_clauses="<<orig<<"\n";
}
''')
cc = shutil.which("c++") or shutil.which("g++")
assert cc
subprocess.run([cc,"-std=c++17","-O3","-DNDEBUG",str(d/"rup.cpp"),"-o",str(d/"rup")],check=True)
(d/"check.py").write_text(r'''
from pathlib import Path
import hashlib, json, subprocess, sys
d=Path(__file__).resolve().parent
def check(y):
    base=d/f"y{y:02d}"
    cnf,proof=base.with_suffix(".cnf"),base.with_suffix(".drup")
    result=subprocess.run([str(d/"rup"),str(cnf),str(proof)],capture_output=True,text=True)
    if result.returncode:
        raise RuntimeError(f"{base.name}: {result.stdout} {result.stderr}")
    def sha(p):
        with p.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
    record=dict(y=y,check=result.stdout.strip(),cnf_sha256=sha(cnf),proof_sha256=sha(proof))
    base.with_suffix(".verified.json").write_text(json.dumps(record))
    print(record,flush=True)
if __name__=="__main__":
    for y in sys.argv[1:]: check(int(y))
''')
sys.path.insert(0,str(d))
import check, search
for y in (2,3,4,5):
    check.check(y)
for y in (6,7):
    remaining = 255 - (time.monotonic()-start)
    if remaining < 15:
        break
    ans = search.run(y,min(remaining,120))
    if ans is True:
        break
    if ans is False and time.monotonic()-start < 240:
        check.check(y)
```
