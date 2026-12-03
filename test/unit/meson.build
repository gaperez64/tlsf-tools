# Internal units: these may include libtlsf's private headers.

# Track the declarations as configure dependencies too: a new field must be
# classified even when it fits in existing union storage or struct padding.
run_command(python3, files('set_dedup_field_inventory.py'),
  meson.project_source_root(), files('../../include/tlsf/ast.h'),
  files('../../proofs/TlsfProofs/SetDedup.lean'), check: true)
set_dedup = executable('set_dedup', 'set_dedup.c',
  c_args: ['-UNDEBUG', '-Werror=switch'], dependencies: tlsf_internal_dep)
test('set_dedup', set_dedup)
frontend_budget = executable('frontend_budget', 'frontend_budget.c',
  c_args: ['-UNDEBUG'], dependencies: tlsf_internal_dep)
test('frontend_budget', frontend_budget, is_parallel: false)
integer_literal = executable('integer_literal', 'integer_literal.c',
  c_args: ['-UNDEBUG'], dependencies: tlsf_internal_dep,
  sources: [bison_out[1], flex_out[1]])
test('integer_literal_116', integer_literal)
checked_arithmetic = executable('checked_arithmetic', 'checked_arithmetic.c',
  c_args: ['-UNDEBUG'], dependencies: tlsf_internal_dep)
test('checked_arithmetic_115', checked_arithmetic)
expansion_scope = executable('expansion_scope', 'expansion_scope.c',
  c_args: ['-UNDEBUG'], dependencies: tlsf_internal_dep)
test('expansion_scope', expansion_scope)
normalize_bounds = executable('normalize_bounds', 'normalize_bounds.c',
  c_args: ['-UNDEBUG'], dependencies: tlsf_internal_dep)
test('normalize_bounds', normalize_bounds)
normalize_stats = executable('normalize_stats', 'normalize_stats.c',
  c_args: ['-UNDEBUG'], dependencies: tlsf_internal_dep)
test('normalize_stats', normalize_stats)
next_strength = executable('next_strength', 'next_strength.c',
  c_args: ['-UNDEBUG'], dependencies: tlsf_internal_dep)
test('next_strength_117', next_strength)
obfuscate = executable('obfuscate', 'obfuscate.c',
  c_args: ['-UNDEBUG'], dependencies: tlsf_internal_dep)
test('obfuscate_145', obfuscate,
  args: [files('../fixtures/obfuscate_every.tlsf')])
test('set_dedup_field_inventory', python3,
  args: [files('set_dedup_field_inventory.py'), meson.project_source_root()])

gr1_export_stream = executable('gr1_export_stream', 'gr1_export_stream.c',
  dependencies: tlsf_internal_dep)
test('gr1_export_stream', gr1_export_stream)
if host_machine.system() == 'linux'
  # glibc has fopencookie, but no funopen. Compile the production BSD branch
  # against a test bridge, including Darwin's eager open_memstream publication.
  gr1_export_stream_bsd = executable('gr1_export_stream_bsd',
    'gr1_export_stream.c', 'gr1_export_stdio.c',
    '../../src/lib/gr1_oxidd.c', c_args: ['-DTLSF_GR1_EXPORT_TEST_BSD'],
    dependencies: tlsf_internal_dep)
  test('gr1_export_stream_bsd', gr1_export_stream_bsd)
endif

dpa_dump = executable('dpa_dump', 'dpa_dump.c', dependencies: tlsf_internal_dep)
test('dpa_translation_hashes', dpa_dump,
  args: ['--golden', meson.project_source_root() / 'test/fixtures/golden/translation/hashes.tsv'],
  timeout: 300, is_parallel: false)
test('dpa_dag_translation_hashes', dpa_dump,
  args: ['--golden', meson.project_source_root() / 'test/fixtures/golden/translation/dag/hashes.tsv'],
  timeout: 120, is_parallel: false)
if research_tools
  tv_inventory = executable('tv_inventory', '../../tools/golden/tv_inventory.cc',
    link_args: ['-Wl,--wrap=dpa_buchi_create'], dependencies: tlsf_internal_dep)
endif

dpa_equivalence = executable('dpa_equivalence', 'dpa_equivalence.cpp',
  cpp_args: ['-DDPA_GOLDEN_DIR="' + (meson.project_source_root() / 'test/fixtures/golden/dpa') + '"'],
  dependencies: tlsf_internal_dep)
if host_machine.system() == 'linux'
  dpa_contract = executable('dpa_contract', 'dpa_contract.c',
    c_args: ['-UNDEBUG'],
    link_args: ['-Wl,--wrap=oxidd_host_calloc', '-Wl,--wrap=oxidd_bdd_ite',
      '-Wl,--wrap=oxidd_bdd_not', '-Wl,--wrap=oxidd_bdd_and',
      '-Wl,--wrap=oxidd_bdd_or', '-Wl,--wrap=oxidd_bdd_cofactor_false',
      '-Wl,--wrap=oxidd_bdd_cofactor_true'],
    dependencies: tlsf_internal_dep)
  test('dpa_contract', dpa_contract, timeout: 120)
  rank_wraps = ['ref', 'unref', 'not', 'true', 'false', 'var', 'and', 'or',
                'xor', 'equiv', 'forall', 'exists', 'restrict', 'substitute',
                'cofactor_true', 'cofactor_false', 'cofactors', 'apply_exists']
  rank_link_args = []
  foreach name : rank_wraps
    rank_link_args += ['-Wl,--wrap=oxidd_bdd_' + name]
  endforeach
  gr1_check_rank = executable('gr1_check_rank', 'gr1_check_rank.c',
    override_options: ['b_lto=false'], link_args: rank_link_args,
    dependencies: tlsf_internal_dep)
  test('gr1_check_rank', gr1_check_rank, timeout: 120, is_parallel: false)
  if research_tools
    foreach suite : ['certcheck', 'unreal_certificate', 'region']
      test('gr1_rank_' + suite, python3,
        args: [files('../oracle/test_gr1_' + suite + '.py'),
               '--solver', exe['tlsfsolve'], '--checker', gr1_check_rank,
               '--games', '16'],
        timeout: 180, is_parallel: false)
    endforeach
    test('gr1_rank_check_order', python3,
      args: [files('../oracle/test_gr1_check_order.py'),
             '--solver', exe['tlsfsolve'], '--checker', gr1_check_rank],
      timeout: 120, is_parallel: false)
  endif
  # Use the existing production library. Non-LTO test allocation/manager seams
  # keep the observers visible even when that library was built with LTO.
  dpa_deadline = executable('dpa_deadline', 'dpa_deadline.c',
    c_args: ['-UNDEBUG'],
    override_options: ['b_lto=false'],
    link_args: ['-Wl,--wrap=clock_gettime', '-Wl,--wrap=free'],
    dependencies: tlsf_internal_dep)
  test('dpa_deadline', dpa_deadline, timeout: 120)
else
  message('SKIP dpa_contract and dpa_deadline: require GNU ld --wrap')
endif
test('dpa_equivalence', dpa_equivalence, timeout: 120)
# Full rows captured from the unchanged 3463a86 library with --write-rows.
test('dpa_row_identity', dpa_equivalence, args: ['--rows'], timeout: 120)
test('dpa_buchi_goldens', dpa_equivalence, args: ['--buchi'], timeout: 120)
test('dpa_equivalence_research', dpa_equivalence,
  args: ['--allow-unproved'], timeout: 120)
test('dpa_limits', dpa_equivalence,
  args: [files('dpa_limits.ltl'), '--allow-unproved', '--expect-bdd-limit'],
  timeout: 120)
dpa_stage2 = executable('dpa_stage2', 'dpa_stage2.c',
  c_args: ['-UNDEBUG'], dependencies: tlsf_internal_dep)
test('dpa_stage2', dpa_stage2, timeout: 120)
foreach mode : ['default', 'research']
  test('dpa_random_' + mode, python3,
    args: [files('dpa_random.py'), dpa_equivalence,
           meson.project_source_root() / 'test/fixtures/golden/dpa/random.ltl', mode],
    timeout: 120)
endforeach
dpa_admission = executable('dpa_admission', 'dpa_admission.c',
  dependencies: tlsf_internal_dep)
test('dpa_delta2', python3, args: [files('dpa_delta2.py'), dpa_equivalence,
  meson.project_source_root() / 'test/fixtures/golden/dpa/delta2.ltl'], timeout: 300)

if host_machine.system() == 'linux'
  objective_cli = static_library('objective-cli',
    files('../../src/tools/tlsf2ltl/main.c'),
    c_args: ['-Dmain=objective_cli_main'], dependencies: tool_dep)
  objective_alloc_exe = executable('objective_alloc', 'objective_alloc.c',
    files('../../src/lib/arena.c'), c_args: ['-DTLSF_ARENA_FAULT'],
    link_with: objective_cli,
    link_args: ['-Wl,--wrap=build_spec_formula', '-Wl,--wrap=malloc',
                '-Wl,--wrap=calloc', '-Wl,--wrap=realloc',
                '-Wl,--wrap=open_memstream', '-Wl,--wrap=fmemopen',
                '-Wl,--wrap=fputc', '-Wl,--wrap=fputs', '-Wl,--wrap=fprintf',
                '-Wl,--wrap=__fprintf_chk',
                '-Wl,--wrap=cover_build', '-Wl,--wrap=csnf_compose',
                '-Wl,--wrap=spec_adapt_target'],
    dependencies: tool_dep)
  test('objective_alloc', objective_alloc_exe, timeout: 120)
else
  message('SKIP objective_alloc: requires GNU ld --wrap and /proc/self/fd')
endif

if research_tools
  pruning_cache = executable('pruning_cache', 'pruning_cache.c',
    link_args: ['-Wl,--wrap=env_witness_search'],
    dependencies: tlsf_internal_dep)
  test('pruning_cache', pruning_cache)
  assertion_check_targets += [pruning_cache]
  phase_b_probe = executable('phase_b_probe', 'phase_b_probe.c',
    c_args: ['-UNDEBUG'],
    dependencies: tlsf_internal_dep)
  residual_fault = executable('residual-fault', 'research_fault.c',
    files('../../src/tools/tlsfresidual/main.c'),
    c_args: ['-DRESIDUAL_FAULT'],
    link_args: ['-Wl,--wrap=residual_cluster_keys', '-Wl,--wrap=malloc'],
    dependencies: tool_dep)
  template_fault = executable('template-fault', 'research_fault.c',
    files('../../src/tools/tlsftemplates/main.c'),
    link_args: ['-Wl,--wrap=csnf_emit_lines', '-Wl,--wrap=csnf_emit_text',
                '-Wl,--wrap=open_memstream'],
    dependencies: tool_dep)
  composition_fault = executable('composition-fault', 'research_fault.c',
    tools['tlsfcompose']['sources'], files('../../src/lib/arena.c'),
    c_args: ['-DCOMPOSITION_FAULT', '-DTLSF_ARENA_FAULT'],
    link_args: ['-Wl,--wrap=csnf_compose', '-Wl,--wrap=malloc',
                '-Wl,--wrap=calloc', '-Wl,--wrap=realloc'],
    dependencies: tools['tlsfcompose']['dependencies'])
  composition_callers = {'tlsfcompose': composition_fault}
  foreach name : ['tlsftemplates', 'tlsfresidual', 'tlsfbenchgraph']
    composition_callers += {name: executable(name + '-composition-fault',
      'research_fault.c', tools[name]['sources'], files('../../src/lib/arena.c'),
      c_args: ['-DCOMPOSITION_FAULT', '-DTLSF_ARENA_FAULT'],
      link_args: ['-Wl,--wrap=csnf_compose', '-Wl,--wrap=malloc',
                  '-Wl,--wrap=calloc', '-Wl,--wrap=realloc'],
      dependencies: tools[name]['dependencies'])}
  endforeach
endif

# Header-only: the SIMD kernels in src/lib/simd.h.
simd_check_exe = executable('simd_check', 'simd_check.c',
                            include_directories: lib_inc)
test('simd_kernels', simd_check_exe)

native_contract_api_exe = executable('native_contract_api',
  'native_contract_api.cpp', reduction_contract_hooks, gr1_reduction_source,
  cpp_args: ['-DTLSF_GR1_REDUCTION_TEST_FAULT'],
  dependencies: tlsf_internal_dep)
test('native_contract_validators', native_contract_api_exe)
native_env_contract_api_exe = executable('native_env_contract_api',
  'native_env_contract_api.cpp', dependencies: tlsf_internal_dep)
test('native_env_contract_validators', native_env_contract_api_exe)
assertion_check_targets += [native_contract_api_exe, native_env_contract_api_exe]
# gr1_lift.cc again, with its fault hooks compiled in; its own object takes
# precedence over the library's copy.
native_lift_api_exe = executable('native_lift_api',
  'native_lift_api.cpp', gr1_lift_source,
  cpp_args: ['-DTLSF_GR1_LIFT_TEST_FAULT'],
  dependencies: tlsf_internal_dep)
test('native_lift_api', native_lift_api_exe, timeout: 60, is_parallel: false)
foreach fixture : ['sizeof', 'tied', 'ordered', 'incomplete_budget']
  foreach both : [false, true]
    test('native_legacy_' + fixture + (both ? '_both' : '_api'), native_lift_api_exe,
      args: ['--legacy-axes', files('../fixtures/legacy_' + fixture + '.tlsf')] +
        (both ? ['--both'] : []),
      timeout: 120, is_parallel: false)
  endforeach
endforeach
test('native_fold_api', native_lift_api_exe,
  args: ['--fold', files('../fixtures/encoded_fold.tlsf')],
  timeout: 60, is_parallel: false)
test('fold_source_guard', python3,
  args: [files('fold_source_guard.py'), meson.project_source_root()])
test('native_fold_budgets', native_lift_api_exe,
  args: ['--fold-review', files('../fixtures/encoded_fold.tlsf')],
  timeout: 60, is_parallel: false)
test('native_fold_frontend_budgets', native_lift_api_exe,
  args: ['--fold-frontend', files('../fixtures/encoded_fold.tlsf')],
  timeout: 60, is_parallel: false)
test('native_fold_depth', native_lift_api_exe,
  args: ['--fold-depth', files('../fixtures/encoded_fold.tlsf')],
  timeout: 120, is_parallel: false)
native_both_api_exe = executable('native_both_api',
  'native_both_api.cpp', gr1_lift_source, gr1_env_lift_source,
  cpp_args: ['-DTLSF_GR1_LIFT_TEST_FAULT'],
  dependencies: tlsf_internal_dep)
# Allow at least 2.5x the slowest local/coverage run; estimate missing coverage
# at 2x local time, with extra headroom for unoptimized debug builds.
test('native_parametric_fold_api', native_lift_api_exe,
  args: ['--param', files('../fixtures/parametric_fold.tlsf')],
  timeout: get_option('buildtype') == 'debug' ? 480 : 240, is_parallel: false)
test('native_parametric_fold_both', native_both_api_exe,
  args: ['--param', files('../fixtures/parametric_fold.tlsf')],
  # Aggregate default-routing regressions and all parametric fault cases.
  timeout: get_option('buildtype') == 'debug' ? 840 : 420, is_parallel: false)
# Keep the paired multi-parameter runs separate from the fault panels.
test('native_fold_axes_api', native_lift_api_exe,
  args: ['--fold-axes', files('../fixtures/encoded_fold.tlsf')],
  timeout: get_option('buildtype') == 'debug' ? 180 : 90, is_parallel: false)
test('native_fold_axes_both', native_lift_api_exe,
  args: ['--fold-axes', files('../fixtures/encoded_fold.tlsf'), '--both'],
  timeout: get_option('buildtype') == 'debug' ? 240 : 120, is_parallel: false)
test('native_parametric_axes_api', native_lift_api_exe,
  args: ['--param-axes', files('../fixtures/parametric_fold.tlsf')],
  timeout: get_option('buildtype') == 'debug' ? 300 : 150, is_parallel: false)
test('native_parametric_axes_both', native_both_api_exe,
  args: ['--param-axes', files('../fixtures/parametric_fold.tlsf')],
  # Several complete default-API runs, including preserved legacy probes.
  timeout: get_option('buildtype') == 'debug' ? 600 : 300, is_parallel: false)
test('native_parametric_activation_api', native_lift_api_exe,
  args: ['--param-activation', files('../fixtures/parametric_fold.tlsf')],
  timeout: get_option('buildtype') == 'debug' ? 120 : 60, is_parallel: false)
test('native_parametric_activation_both', native_both_api_exe,
  args: ['--param-activation', files('../fixtures/parametric_fold.tlsf')],
  timeout: get_option('buildtype') == 'debug' ? 240 : 120, is_parallel: false)
test('native_both_api', native_both_api_exe,
  args: files('../oracle/env_lift_one.tlsf'),
  # Aggregate of many worker runs, including deliberate deadline injections.
  timeout: get_option('buildtype') == 'debug' ? 840 : 420,
  is_parallel: false)
# Three added corruption cases each retain the worker's 30-second deadline.
test('native_failure_census', native_both_api_exe,
  args: [files('../oracle/env_lift_one.tlsf'), '--fault-census',
         files('../fixtures/encoded_fold.tlsf'),
         files('../fixtures/parametric_fold.tlsf')],
  # Include the parametric fault panel and headroom for coverage.
  timeout: get_option('buildtype') == 'debug' ? 1200 : 600,
  is_parallel: false)
test('native_corruption_guards', native_both_api_exe,
  args: [files('../oracle/env_lift_one.tlsf'), '--corruption-guards'],
  timeout: get_option('buildtype') == 'debug' ? 180 : 90,
  is_parallel: false)
native_real_both_api_exe = executable('native_real_both_api',
  'native_real_both_api.cpp', gr1_lift_source, gr1_env_lift_source,
  cpp_args: ['-DTLSF_GR1_LIFT_TEST_FAULT'],
  dependencies: tlsf_internal_dep)
test('native_real_both_api', native_real_both_api_exe,
  args: files('../oracle/env_lift_one.tlsf'),
  timeout: 30, is_parallel: false)
native_env_real_api_exe = executable('native_env_real_api',
  'native_env_real_api.cpp', dependencies: tlsf_internal_dep)
test('native_env_real_negative_control', native_env_real_api_exe,
  timeout: 90, is_parallel: false)
env_rank_fault_probe_exe = executable('env_rank_fault_probe',
  'env_rank_probe.cpp', gr1_lift_source, gr1_env_lift_source,
  cpp_args: ['-DTLSF_GR1_LIFT_TEST_FAULT'],
  dependencies: tlsf_internal_dep)

if research_tools
  oxidd_memory_test = executable('oxidd_memory_test', 'oxidd_memory.c',
    link_args: ['-Wl,--wrap=oxidd_bdd_and', '-Wl,--wrap=oxidd_bdd_substitute',
                '-Wl,--wrap=oxidd_bdd_apply_exists', '-Wl,--wrap=oxidd_bdd_forall',
                '-Wl,--wrap=oxidd_bdd_exists', '-Wl,--wrap=oxidd_bdd_restrict',
                '-Wl,--wrap=calloc', '-Wl,--wrap=oxidd_host_realloc'],
    dependencies: tlsf_oxidd_dep)
  test('oxidd_memory', oxidd_memory_test)

  aiger_game_roundtrip_exe = executable('aiger-game-roundtrip',
    'aiger_game_roundtrip.c', dependencies: tlsf_oxidd_dep)
  test('aiger_game_roundtrip', aiger_game_roundtrip_exe)
endif

if host_machine.system() == 'linux'
  oxidd_runtime_exe = executable('oxidd_runtime', 'oxidd_runtime.c',
                                 dependencies: tlsf_internal_dep)
  assertion_check_targets += [oxidd_runtime_exe]
  foreach mib : ['0', '64', '512', '1024', '2048', '32768']
    test('oxidd_runtime_' + mib, oxidd_runtime_exe, args: [mib],
         is_parallel: false)
  endforeach
else
  message('SKIP oxidd_runtime_*: Linux RLIMIT_AS worker-stack contract')
endif

# Diagnostic inventory; not a test and never used by the production reducer.
gr1_admission = executable('gr1_admission', 'gr1_admission.cpp',
  dependencies: tlsf_internal_dep, build_by_default: false)
gr1_general_policy = executable('gr1_general_policy', 'gr1_general_policy.c',
  dependencies: tlsf_internal_dep)
test('gr1_general_policy', gr1_general_policy)
env_witness = executable('env_witness', 'env_witness.c',
  c_args: ['-UNDEBUG'], dependencies: tlsf_internal_dep)
test('env_witness', env_witness)

printer_pairs = executable('printer_pairs', 'printer_pairs.c', dependencies: tlsf_internal_dep)
