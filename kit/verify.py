#!/usr/bin/env python3
"""Verification kit for f(4,2) = 18615 -- single entry point (kit v2.5).
No optimizer, SAT solver, network or version-control checkout is used.

Stages (each must succeed, in this order; a missing file or a failed stage stops the
run with a non-zero exit status and no verdict):
  0. manifest: SHA-256 of every file of the kit;
  1. first implementation (first/): the finite builder, the block enumeration with the
     integer certificate, and the two-certificate cut -- recomputes the finite base,
     compares the catalogue, evaluates both potential tables and the obstruction, runs
     eight mathematical negative controls;
  2. second implementation: paper_check.py, written from the definitions of the paper;
     recomputes everything, compares with the supplied files and with the arcs and cut
     of stage 1, runs seven negative controls and checks the witness by the distance
     criterion;
  3. witness: C++17 factor-by-factor Zimin-type check of w18614.txt
     (self-test, then all 173249805 factors);
  4. two small examples of the paper, reconstructed by direct border tests;
  5. third enumeration: fable_check.py, a separately written (not blind) program that
     enumerates the block walks from all 3502 entry labels, compares the whole map
     key -> maximal internal advance with the supplied catalogue, applies targeted
     negative controls to that comparison, and recomputes the descriptive numbers
     printed in the paper (see NUMBERS_MAP.md);
  6. data of the formal proof: lean_data_check.py reads the finite data stored in the
     Lean sources (directory ../lean, or --lean DIR) as text and compares them with the
     arcs computed in stage 1, with both tables, with the set U and with the witness.
     --without-lean omits this stage for a copy of the kit without the Lean sources;
     the verdict then says that the comparison was not made.
Every stage is mandatory; no stage runs longer than 900 seconds (a time-out is a failure).
Running under `python3 -O` disables nothing: no assert carries a mathematical check.
Usage: python3 verify.py [--output NEW_DIRECTORY] [--cxx g++] [--lean DIR | --without-lean]
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

WITNESS_SHA = 'b8bb0e845c8669b9fb7e9bceb87fcd35ce3ed5c5d63f4a6fedd6086889f27404'
KIT_VERSION = 'v2.5'
STAGE_LIMIT = 900        # seconds; upper limit for every single stage


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path, default=Path('verification-run'))
    ap.add_argument('--cxx', default='g++')
    ap.add_argument('--lean', type=Path, default=None, help='directory of the Lean development (default: ../lean)')
    ap.add_argument('--without-lean', action='store_true', help='omit stage 6 (no Lean sources at hand)')
    args = ap.parse_args()
    root = Path(__file__).resolve().parent
    manifest = json.loads((root/'MANIFEST.json').read_text())
    require(manifest.get('kit_version') == KIT_VERSION, 'manifest is not that of kit ' + KIT_VERSION)
    names = set()
    for item in manifest['files']:
        name = item['path']
        rel = Path(name)
        require(not rel.is_absolute() and '..' not in rel.parts and name not in names, 'bad manifest path')
        names.add(name)
        p = root/rel
        require(root in p.resolve().parents and p.is_file(), 'missing/unsafe input ' + name)
        b = p.read_bytes()
        require(len(b) == item['bytes'] and hashlib.sha256(b).hexdigest() == item['sha256'], 'changed input ' + name)
    for needed in ('verify.py', 'paper_check.py', 'example_check.py', 'fable_check.py', 'lean_data_check.py',
                   'NUMBERS_MAP.md', 'first/independent_cut.py', 'first/independent_block_audit.py',
                   'first/independent_check.py', 'witness/independent_zimin.cpp',
                   'data/chain-07/witnesses/w18614.txt', 'data/chain-07/inputs/block_cert_18616.tsv.gz',
                   'data/chain-07/certs/face_ipm_q1e8.tsv.gz', 'data/chain-04/inputs/blocks_catalog.tsv.gz',
                   'data/chain-07/proofs/F1_frame/cuts.json.gz', 'data/frame-cut.json'):
        require(needed in names, 'manifest lacks required file ' + needed)
    require(not (args.lean is not None and args.without_lean), '--lean and --without-lean exclude each other')
    lean = None if args.without_lean else (args.lean if args.lean is not None else root.parent/'lean').resolve()
    require(lean is None or (lean/'Zimin/Main.lean').is_file(),
            'Lean sources not found (expected ../lean, or use --lean DIR); --without-lean omits stage 6')
    out = args.output.resolve()
    require(not out.exists(), 'output must be a new directory')
    cxx = shutil.which(args.cxx)
    require(cxx is not None, 'C++17 compiler unavailable')
    out.mkdir(parents=True)
    env = {'PATH': os.environ.get('PATH', '/usr/bin:/bin'), 'HOME': str(out/'home'), 'LANG': 'C.UTF-8'}
    (out/'home').mkdir()
    ledger = []

    def run(label, command, timeout):
        start = time.monotonic()
        with (out/(label+'.stdout')).open('w') as so, (out/(label+'.stderr')).open('w') as se:
            cp = subprocess.run(command, cwd=root, env=env, stdout=so, stderr=se, timeout=timeout)
        ledger.append({'stage': label, 'command': list(map(str, command)), 'returncode': cp.returncode,
                       'wall_seconds': time.monotonic()-start})
        (out/'runs.json').write_text(json.dumps(ledger, indent=2)+'\n')
        require(cp.returncode == 0, label+' did not complete successfully; see logs')
    src = root
    py = [sys.executable, '-E', '-s', '-B', '-O']
    # Stage 1: the first implementation.
    run('upper', py+[str(src/'first/independent_cut.py'), str(src), str(out/'upper')], STAGE_LIMIT)
    upper = json.loads((out/'upper/independent-cut-results.json').read_text())
    require(upper['strict_upper_f'] == 18615, 'wrong upper threshold')
    require(upper['phi0'] == 18616 and upper['phi_star_scaled'] == 1861600000083, 'certificate values differ')
    require(upper['cuts']['frame']['entering_both_affordable'] == 0, 'affordable column enters the cut')
    require(upper['cuts']['frame']['strict_gap_scaled'] == 126348, 'obstruction margin differs')
    require(len(upper['negative_controls']) == 8, 'upper controls incomplete')
    # Stage 2: the second implementation, compared with stage 1.
    run('paper-check', py+[str(root/'paper_check.py'), str(src), str(out/'paper-check'),
                           '--accepted-run', str(out/'upper')], STAGE_LIMIT)
    pc = json.loads((out/'paper-check/paper-check.json').read_text())
    require(pc['status'] == 'PASS', 'paper route did not pass')
    require(pc['tables']['phi0'] == 18616 and pc['tables']['phi_star'] == 1861600000083, 'paper route: certificate values')
    require(pc['obstruction']['entering_both'] == 0 and pc['obstruction']['margin'] == 126348, 'paper route: obstruction')
    require(pc['walks']['keys'] == 55814 and pc['walks']['walks'] == 57052, 'paper route: catalogue size')
    require(pc.get('accepted_route_comparison', '').startswith('all 139834 columns'), 'routes were not compared')
    require(len(pc['controls']) == 7, 'paper route: controls incomplete')
    require(pc['witness']['length'] == 18614, 'paper route: witness length')
    shipped = (root/'data/frame-cut.json').read_text()
    require(shipped == (out/'paper-check/frame-cut.json').read_text(), 'shipped frame-cut.json differs from the recomputed set U')
    # Stage 3: the witness, factor by factor.
    exe = out/'check_word'
    run('compile', [cxx, '-std=c++17', '-O2', str(src/'witness/independent_zimin.cpp'), '-o', str(exe)], 300)
    run('word-selftest', [str(exe), '--self-test'], 300)
    require('SELFTEST PASS' in (out/'word-selftest.stdout').read_text(), 'selftest not reported')
    word = src/'data/chain-07/witnesses/w18614.txt'
    letters = word.read_text().splitlines()[0]
    require(len(letters) == 18614 and set(letters) <= {'0', '1'}, 'bad witness')
    require(hashlib.sha256(letters.encode()).hexdigest() == WITNESS_SHA, 'wrong witness bytes')
    run('word', [str(exe), str(word)], 600)
    result = json.loads((out/'word.stdout').read_text())
    require(result['length'] == 18614 and result['factors_checked'] == 173249805
            and result['max_zimin_type'] == 3 and result['Z4_free'] is True, 'witness not fully checked')
    # Stage 4: exact small pedagogical examples, independent of the catalogues.
    run('examples', py+[str(root/'example_check.py')], 60)
    examples = json.loads((out/'examples.stdout').read_text())
    require(examples['status'] == 'PASS' and len(examples['examples']) == 2,
            'examples of the paper not checked')
    # Stage 5: third, separately written enumeration; whole-map comparison; manuscript numbers.
    run('fable-check', py+[str(root/'fable_check.py'), str(src), str(root/'data/frame-cut.json'),
                           str(out/'fable-check')], STAGE_LIMIT)
    fc = json.loads((out/'fable-check/fable-check.json').read_text())
    require(fc['status'] == 'PASS' and fc['catalogue_file'] == 'pinned', 'third enumeration did not pass')
    cat3 = fc['E_catalogue']
    require(cat3['whole_map_compared'] is True and cat3['entry_labels'] == 3502
            and cat3['keys'] == cat3['keys_compared'] == pc['walks']['keys'] == 55814
            and cat3['walks'] == pc['walks']['walks'] == 57052
            and cat3['longest_walk'] == pc['walks']['max_links'] == 20,
            'third enumeration: catalogue not compared on the whole map, or sizes differ between routes')
    negatives = [c['control'][:3] for c in fc['E_negative_controls']]
    require(negatives == ['N1a', 'N1b', 'N2a', 'N2b', 'N3:', 'N4:']
            and all(c['rejected_by'] for c in fc['E_negative_controls']),
            'third enumeration: negative controls incomplete')
    num = fc['numbers']
    require(fc['numbers_checked'] == len(num) >= 70, 'third enumeration: numbers of the paper incomplete')
    # Agreement of the three routes on quantities that each of them reports.
    require((num['tree.free_words'], num['tree.height'], num['tree.boundary_words'], num['tree.labels'],
             num['labels.triples'], num['labels.max_g'])
            == (pc['tree']['free_words'], pc['tree']['h'], pc['tree']['leaves'], pc['tree']['types'],
                pc['tree']['triples'], pc['tree']['max_g']), 'routes 2 and 3 differ on the tree')
    require(num['loops.pairs'] == pc['loops']['defined_loops']
            and num['loops.first_return_pairs'] == pc['loops']['cl_total'], 'routes 2 and 3 differ on the loops')
    require((num['certs.phi0'], num['certs.phi_star'], num['certs.omission_price_j0'], num['certs.affordable'],
             num['certs.U'], num['certs.entering'], num['certs.entering_within_budget0'],
             num['certs.entering_within_budget_star'], num['certs.entering_within_both'],
             num['certs.least_excess_star'], num['certs.margin'])
            == (pc['tables']['phi0'], pc['tables']['phi_star'], pc['tables']['w0_column0'],
                pc['obstruction']['affordable'], pc['obstruction']['U'], pc['obstruction']['entering'],
                pc['obstruction']['entering_s0_le_1'], pc['obstruction']['entering_sstar_affordable'],
                pc['obstruction']['entering_both'], pc['obstruction']['min_sstar_among_s0_le_1'],
                pc['obstruction']['margin']), 'routes 2 and 3 differ on the certificates or the cut')
    require((num['certs.phi0'], num['certs.phi_star'], num['certs.margin'])
            == (upper['phi0'], upper['phi_star_scaled'], upper['cuts']['frame']['strict_gap_scaled']),
            'routes 1 and 3 differ on the certificates')
    require((num['witness.length'], num['witness.links'], num['witness.blocks'], num['witness.path_value'],
             num['witness.loss0'])
            == (pc['witness']['length'], pc['witness']['links'], pc['witness']['blocks'],
                pc['witness']['block_path_value'], pc['witness']['loss_D0']), 'routes 2 and 3 differ on the witness')
    # Stage 6: the finite data stored in the Lean sources against the data of this kit.
    if lean is not None:
        run('lean-data', py+[str(root/'lean_data_check.py'), str(lean), str(root), str(out/'upper'),
                             str(out/'lean-data.json')], STAGE_LIMIT)
        ld = json.loads((out/'lean-data.json').read_text())
        require(ld['status'] == 'PASS' and ld['arcs']['compared'] == 139834
                and ld['arcs']['kinds'] == {'block': 55814, 'triple': 77016, 'start': 3502, 'end': 3502}
                and ld['d0']['potentials_compared'] == ld['d1']['potentials_compared'] == 7006
                and ld['d0']['prices_compared'] == ld['d1']['prices_compared'] == 3502
                and ld['cut']['in_U'] == num['certs.U'] and ld['witness']['sha256'] == WITNESS_SHA,
                'the data of the Lean sources were not fully compared')
        lean_note = 'all 139834 arcs, both tables, the set U and the witness of the Lean sources equal those of the kit'
    else:
        lean_note = 'NOT COMPARED (--without-lean)'
    summary = {'kit_version': manifest['kit_version'], 'status': 'PASS',
               'maximum_avoiding_length': 18614, 'f_4_2': 18615,
               'upper_first_implementation': 'finite base, block enumeration, both tables and the cut, recomputed',
               'upper_second_implementation': 'paper_check.py recomputed; catalogue vs supplied data; '
                                              'all arcs, D0 reduced costs and the cut vs the first implementation',
               'examples': 'two examples checked by direct recursive border tests',
               'third_enumeration': 'fable_check.py (separately written, not blind): all 3502 entry labels, '
                                    'whole map key -> maximal advance equal to the supplied catalogue; '
                                    '%d negative controls rejected; %d numbers of the paper reproduced'
                                    % (len(negatives), len(num)),
               'lower': 'all-factor C++ check; distance criterion in paper_check.py',
               'lean_data': lean_note,
               'runs': ledger}
    (out/'RESULT.json').write_text(json.dumps(summary, indent=2)+'\n')
    print('VERIFIED: f(4,2)=18615; maximum Z4-avoiding binary length=18614')
    print('Two computational routes for the upper bound agree; the witness was checked factor by factor.')
    print('Third enumeration: the whole block catalogue (55814 keys) was re-enumerated and compared; '
          '%d numbers of the paper reproduced.' % len(num))
    print('Data of the Lean sources: ' + lean_note + '.')
    print('This replays finite computations with ordinary programs; the formal proof is in the Lean development.')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as ex:
        print('FAIL OR INCOMPLETE: '+str(ex), file=sys.stderr)
        sys.exit(1)
